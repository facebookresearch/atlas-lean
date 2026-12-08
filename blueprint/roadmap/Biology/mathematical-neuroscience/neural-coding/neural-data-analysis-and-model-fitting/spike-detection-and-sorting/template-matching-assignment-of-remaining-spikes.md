# Template-matching assignment of remaining spikes

This page is about the last step of spike sorting. After the clusters have been selected, some detected waveforms belong to no cluster, so the question is how to assign each of them to a cluster or mark it as noise.

**Setting.** Each detected spike is a waveform of 64 samples, and $x_i$ is its value at sample $i$. For a selected cluster, the centroid is the mean waveform of its spikes, and $\mathrm{var}(x_i)$ is the variance of $x_i$ across the waveforms of that cluster. $\sigma_T$ is the measure of the cluster's total variance defined below, and the distance between a waveform and a centroid is the Euclidean distance between the two 64-sample vectors.

**Definition.** Remaining waveforms are assigned by template matching to the nearest cluster centroid if their Euclidean distance is below $3\sigma_T$, where $\sigma_T = \sum_{i=1}^{64}\mathrm{var}(x_i)$ is the measure of the cluster's total variance; otherwise they are labelled noise.

## Sources

- F. J. Chaure, H. G. Rey, R. Quian Quiroga, "A novel and fully automatic spike-sorting implementation with variable number of features", Journal of Neurophysiology (2018), Methods, SPC and template-matching paragraph, <https://doi.org/10.1152/jn.00339.2018> (PMC6230803).
