# Spike detection and sorting

Extracellular recordings mix the action potentials of several nearby neurons with background noise. Spike sorting detects events with a threshold set from a robust estimate of the noise level, represents each waveform by a few informative features, clusters the features, and assigns the clusters to putative single neurons. Superparamagnetic clustering provides a whole path of partitions indexed by a temperature, from which clusters are selected by size-increment, overlap and regime-border rules.

- [Median-based spike-detection threshold](median-based-spike-detection-threshold.md)
- [Haar wavelet features with Lilliefors selection](haar-wavelet-features-with-lilliefors-selection.md)
- [Peak selection on the SPC temperature path](peak-selection-on-the-spc-temperature-path.md)
- [SPC regime-border detection](spc-regime-border-detection.md)
- [Overlap-coefficient inclusion criterion](overlap-coefficient-inclusion-criterion.md)
- [Template-matching assignment of remaining spikes](template-matching-assignment-of-remaining-spikes.md)
