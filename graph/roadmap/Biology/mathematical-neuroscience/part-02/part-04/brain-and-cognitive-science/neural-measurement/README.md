# Measuring and predicting spikes

A histogram describes what was recorded; an encoding model assigns probabilities to possible recordings; a decoder asks which stimulus could have produced one. Work in that order before interpreting the quality of a fitted model.

1. [Construct a peristimulus time histogram](peristimulus-time-histogram.md). Mark the event that aligns the trials and account for the exposure in each bar.
2. [Specify a Poisson spike-count encoding model](poisson-spike-count-encoding.md). Decide what the counts are conditionally independent of and retain the units of the rate.
3. [Decode a stimulus from population counts](population-count-decoder.md). Check what an observation of zero spikes contributes to the odds.
4. [Fit a log-linear encoding model](spike-encoding-likelihood-curvature.md). Separate curvature, parameter identifiability and the existence of a finite estimate.
5. [Score a predicted train in bits per spike](predictive-bits-per-spike.md). Compare the same held-out events and exposure under both models.

## What an instrument measures

- [Event-related fMRI design and estimable contrasts](fmri-design-and-contrasts.md): test a difference in an indirect hemodynamic measurement, not in individual spikes.
- [Source ambiguity in an EEG or MEG lead field](eeg-meg-lead-field.md): exhibit different source configurations that produce the same sensor pattern.
- [Poisson spike-count encoding](poisson-spike-count-encoding.md)

- [Peristimulus time histogram](peristimulus-time-histogram.md)

- [Spike Count](spike-count.md)
- [Posterior odds from population spike counts](population-count-decoder.md)

- [Curvature of a log-linear spike-count likelihood](spike-encoding-likelihood-curvature.md)
