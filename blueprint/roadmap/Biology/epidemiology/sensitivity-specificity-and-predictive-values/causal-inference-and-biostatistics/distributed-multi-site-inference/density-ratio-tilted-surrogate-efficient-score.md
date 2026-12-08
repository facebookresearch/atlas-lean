# Density-ratio-tilted surrogate efficient score for multi-site data with site-specific nuisance parameters

For equations (2.1), (2.2) and Algorithm 1 of Duan, Ning and Chen, there is a construction that
supplies the efficient scores, their pooled score,
the fixed-true-parameter tilt, the empirical plug-in surrogate, and the message protocol.
The nuisance derivative has zero expectation at the true parameter. For every finite order
`k`, including zero, the site-1 tilt and the pooled score have the same expected derivative
whenever the order-`k` scores are smooth and integrable as specified below.

Local MLE initialization and each nuisance refit maximize the real-valued log-likelihood
only over parameters in the parameter domain with strictly positive density at every local
observation, and the selected estimates must belong to these restricted domains. This
observed-support restriction excludes impossible observations from maximization, since
`Real.log 0 = 0`.

Densities are measurable probability densities on their parameter domain. The support
condition makes every true site law dominated by the reference site's law, so zero
denominators do not discard positive mass. The twice differentiable log-likelihood,
integrable Hessian, and positive definite information express the regularity needed for
nuisance orthogonality. The derivative clause requires only its stated finite-order
regularity, and does not assume analyticity or assert that arbitrary models are infinitely
smooth. Algorithm traces describe solutions on rounds with positive observed reference
densities and nonsingular nuisance Hessian blocks; no unconditional existence or uniqueness
of likelihood maximizers or score roots is asserted. Initial local estimates precede the first
shared-vector broadcast and score uploads; later broadcasts precede nuisance-and-score uploads.
The transcript also includes the broadcast shared vector. Its actual list lengths are bounded
by `3 * K * d`, independently of `n`, giving the claimed `O(Kd)` scalars per round.

## Remarks

**The source's claims beyond the statement above.** Duan, Ning and Chen write: "It can be shown that $E_{\theta_{1}^{*}}\{\nabla_{\beta}^{k}g^{*}(Y_{i1};\beta)\}=E\{\nabla_{\beta}^{k}S(\beta,\Gamma^{*})\}$ holds for any $k\geq 0$ and observation $Y_{i1}$ in the first local site (see Supplementary Material for details)." (Section 2, after the definition of $g^{*}$).

## Sources

- R. Duan, Y. Ning and Y. Chen, *Heterogeneity-aware and communication-efficient distributed statistical inference*, Biometrika 109(1) (2022) 67–83. The refereed version of the preprint cited next; locators and quotations are those of arXiv:1912.09623v2. <https://doi.org/10.1093/biomet/asab007>
- R. Duan, Y. Ning and Y. Chen, *Heterogeneity-aware and communication-efficient distributed statistical inference*, arXiv:1912.09623v2 (2021), Section 2 and Supplementary Material, Lemma S.11. <https://arxiv.org/abs/1912.09623v2>
