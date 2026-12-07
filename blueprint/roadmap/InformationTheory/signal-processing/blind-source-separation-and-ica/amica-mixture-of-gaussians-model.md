# Adaptive mixture ICA (AMICA) generative model

Adaptive Mixture ICA models non-stationary multichannel signals as a finite mixture of linear ICA models, where each model's independent source densities are themselves parameterized as finite Gaussian scale-location mixtures.

**Definition.** Let $d \ge 2$ be the sensor dimension, $M \ge 1$ the number of latent switching ICA models, and $m_i \ge 1$ the number of Gaussian subcomponents for source $i \in \{1, \dots, d\}$. An **Adaptive Mixture ICA (AMICA)** parameter tuple $\Theta = \{(\gamma_h, W^{(h)}, c^{(h)}, \{\alpha_{hij}, \mu_{hij}, \sigma_{hij}^2\})\}$ consists of:

1. model mixing weights $\gamma_h > 0$ with $\sum_{h=1}^M \gamma_h = 1$;
2. invertible demixing matrices $W^{(h)} \in \mathrm{GL}(d, \mathbb{R})$ (with $A^{(h)} = (W^{(h)})^{-1}$) and offsets $c^{(h)} \in \mathbb{R}^d$;
3. for each model $h$ and source $i$, mixture weights $\alpha_{hij} > 0$ ($\sum_{j=1}^{m_i} \alpha_{hij} = 1$), means $\mu_{hij} \in \mathbb{R}$, and variances $\sigma_{hij}^2 > 0$ defining the source density

$$
p_{hi}(s) = \sum_{j=1}^{m_i} \alpha_{hij}\,\mathcal{N}(s; \mu_{hij}, \sigma_{hij}^2).
$$

Given latent model index $H \in \{1, \dots, M\}$ with $\mathbb{P}(H = h) = \gamma_h$ and conditionally independent sources $S_i \mid (H = h) \sim p_{hi}$, the observation $X = A^{(H)} S + c^{(H)}$ has marginal density

$$
p_X(x; \Theta) = \sum_{h=1}^M \gamma_h\,|\det W^{(h)}|\,\prod_{i=1}^d p_{hi}\!\left(\bigl(W^{(h)}(x - c^{(h)})\bigr)_i\right).
$$

When $M = 1$, AMICA reduces to flexible mixture-of-Gaussians ICA capable of modeling both sub-Gaussian and super-Gaussian skewed source densities; when $M > 1$, it captures piecewise-stationary switching spatial regimes. This Gaussian-mixture form is the $\rho_{hij} = 2$ specialization of the general generalized-Gaussian scale-location mixture formulation in Palmer et al. (2008).

## Depends on

- [Instantaneous linear mixing model and ICA equivalence](instantaneous-linear-mixing-model.md)

## Proof depends on

- [Instantaneous linear mixing model and ICA equivalence](instantaneous-linear-mixing-model.md)

## Sources

- J. A. Palmer, S. Makeig, K. Kreutz-Delgado and B. D. Rao, "Newton method for the ICA mixture model", *Proceedings of the IEEE International Conference on Acoustics, Speech and Signal Processing (ICASSP)*, 2008, 1805–1808, Section 2, [doi:10.1109/ICASSP.2008.4517982](https://doi.org/10.1109/ICASSP.2008.4517982).
- S.-H. Hsu, L. Pion-Tonachini, J. Palmer, M. Miyakoshi, S. Makeig and T.-P. Jung, "Modeling brain dynamic state changes with adaptive mixture independent component analysis", *NeuroImage* 183 (2018), 47–61, Section 2, [doi:10.1016/j.neuroimage.2018.08.001](https://doi.org/10.1016/j.neuroimage.2018.08.001).
