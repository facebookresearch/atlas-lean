# Real Calibration Score

The squared calibration score for real forecasts and binary outcomes over `t` rounds.
Each distinct forecast contributes its squared deviation from the bucket's frequency of `true`,
weighted by the fraction of rounds in that bucket. The score of an empty sequence is zero.
