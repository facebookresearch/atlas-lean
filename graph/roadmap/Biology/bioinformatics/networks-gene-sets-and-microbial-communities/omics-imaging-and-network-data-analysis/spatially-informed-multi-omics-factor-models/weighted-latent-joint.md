# Weighted Latent Joint

For fixed observations and strictly positive noise variance in every modality, weight the
product prior on the latent rows by each modality's conditional likelihood raised to its own
power. The prior enters once, and the total mass is the evidence. If a variance is zero, this
construction does not condition on the corresponding noiseless observation.
