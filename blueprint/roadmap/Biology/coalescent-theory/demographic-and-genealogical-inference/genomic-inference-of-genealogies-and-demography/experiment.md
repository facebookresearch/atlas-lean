# Experiment

Two daughter branches each have a survival probability, a split time and a bounded conditional
coalescence age. `T k ω` is the duration of epoch `k` in the four-slot ancestral sample, with `T k
ω ≥ 0` for `k = 2,3,4`; other indices are unused and unconstrained. The sampling construction
draws the two daughter survival flags independently of each other and of the latent durations. It
averages over exchangeable ancestral labels and uniform pair joining independently of the times.
The durations themselves may be dependent.
