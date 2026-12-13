# Latent Gaussian signal and noise correlations

Signal correlations (shared stimulus tuning) and noise correlations (shared trial-to-trial variability) of a neural ensemble can be defined as normalized covariances of a hierarchical model in which a Gaussian latent process and a linear stimulus term drive Bernoulli spiking through a logistic link, and spikes are seen only through calcium dynamics and noisy fluorescence. Estimating the covariances directly from fluorescence avoids the bias of correlating deconvolved spikes. Conventional correlations of spike counts mix signal and noise variability through the logistic nonlinearity and need many trials to converge. For a scalar stimulus and latent inputs held constant over windows of frames, the source's Theorem 1 bounds the bias and variance of the maximum likelihood estimators of $d_j$ and $\Sigma_x$ from fluorescence by those of an oracle estimator that observes $x$ directly plus excess terms that vanish for long windows and low observation noise. Estimation in practice uses variational inference with an inverse-Wishart prior on $\Sigma_x$. (Rupasinghe et al., eLife 10 (2021) e68046, Theorem 1 and Appendix 2, Lemmas 1–3.)

- [Empirical mean](empirical-mean.md)
- [Empirical covariance](empirical-cov.md)
- [Signal covariance](signal-cov.md)
- [Correlation normalization](correlation-of.md)
- [Two-photon forward model](two-photon-forward-model.md)
- [Signal and noise correlations in the two-photon state-space model](signal-and-noise-correlations-in-the-two-photon-state-space-model.md)
