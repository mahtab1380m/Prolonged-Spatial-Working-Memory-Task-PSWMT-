Prolonged Spatial Working Memory Task (PSWMT)

A PsychoPy-based spatial 2-back task designed to study cognitive fatigue during prolonged working memory activity.

About

Participants view circles appearing in different locations on a 3×3 grid and respond when the current position matches the position shown two trials earlier.

The task tracks cognitive performance and subjective fatigue throughout 10 experimental blocks.

Features
Spatial 2-back paradigm with four trial types.
Two-stage practice with feedback.
10 blocks of 200 trials.
Reaction time and accuracy recording.
Mental fatigue, sleepiness, and motivation ratings.
Automatic CSV data logging.
Active/sham session labeling.
Requirements
Python
PsychoPy
arabic-reshaper
python-bidi

Install dependencies:

bash
pip install psychopy arabic-reshaper python-bidi

Running
Open the script in PsychoPy Coder.
Press F5 or click Run.
Enter participant information.
Follow the on-screen instructions.

Data are automatically saved as CSV files in the data/ directory.

Note

Active/sham assignment is supported, but stimulation delivery is not implemented in the current version.
