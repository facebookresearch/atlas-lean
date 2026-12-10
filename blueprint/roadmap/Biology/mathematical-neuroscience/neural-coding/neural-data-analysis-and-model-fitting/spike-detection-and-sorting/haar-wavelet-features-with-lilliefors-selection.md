# Haar wavelet features with Lilliefors selection

This page is about the feature-extraction step of spike sorting. It covers how each detected spike waveform is turned into features for clustering, and which of those features are kept to separate the spikes of different neurons.

**Setting.** Each detected spike is stored as a waveform of 64 samples of the band-pass filtered signal. A four-level Haar wavelet transform is the multiresolution decomposition of the waveform over four scales with the Haar wavelet, and it gives 64 wavelet coefficients per spike. The Lilliefors test is a test of normality based on the Kolmogorov–Smirnov statistic. Here it is applied, for each coefficient, to the values of that coefficient across all detected spikes.

**Definition.** Each detected waveform (64 samples) is decomposed by a four-level Haar wavelet transform; coefficients whose distribution across spikes departs most from normality (Lilliefors test, after discarding values beyond three standard deviations) are kept, since multimodal coefficients separate clusters.

## Sources

- F. J. Chaure, H. G. Rey, R. Quian Quiroga, "A novel and fully automatic spike-sorting implementation with variable number of features", Journal of Neurophysiology (2018), Methods, feature-extraction paragraph (four-scale Haar decomposition and Lilliefors test), <https://doi.org/10.1152/jn.00339.2018> (PMC6230803).
