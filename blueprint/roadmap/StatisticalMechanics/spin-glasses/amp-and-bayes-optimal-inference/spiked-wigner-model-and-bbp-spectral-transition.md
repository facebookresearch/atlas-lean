# Spiked Wigner model and the BBP spectral phase transition

For a rank-one spiked GOE matrix $Y = (\sqrt{\lambda} / N)\, x^* (x^*)^\top + W$ with $\|x^*\|_2^2 / N \to 1$ and $W \sim \mathrm{GOE}(N)$, the top eigenvalue detaches from the semicircle edge $2$ precisely above $\lambda = 1$, where the top eigenvector attains squared overlap $1 - 1/\lambda$.

Let $N \ge 2$, let $\lambda \ge 0$, let $W \sim \mathrm{GOE}(N)$ be normalized with independent entries $W_{ij} \sim \mathcal{N}(0, 1 / N)$ for $i < j$ and $W_{ii} \sim \mathcal{N}(0, 2 / N)$ (so its empirical spectral distribution converges to the Wigner semicircle law on $[-2, 2]$ and $\lambda_{\max}(W) \to 2$ a.s.), and let $x^* \in \mathbb{R}^N$ be a signal vector independent of $W$ satisfying $\|x^*\|_2^2 / N \to 1$ almost surely. Define the *rank-one spiked Wigner matrix*

$$
Y := \frac{\sqrt{\lambda}}{N}\, x^* (x^*)^\top + W = \sqrt{\lambda}\, \frac{\|x^*\|_2^2}{N}\, u u^\top + W,
\qquad
u := \frac{x^*}{\|x^*\|_2} \in S^{N-1}(1)
$$

(equivalently, rescaling by $\sqrt{N}$ gives the unit-noise-variance channel $\widetilde{Y} = \sqrt{N}\, Y = \sqrt{\lambda / N}\, x^*(x^*)^\top + Z$ with $Z_{ij} \sim \mathcal{N}(0, 1)$ for $i < j$ and $Z_{ii} \sim \mathcal{N}(0, 2)$). Let $\lambda_1(Y) \ge \lambda_2(Y) \ge \dots \ge \lambda_N(Y)$ be the eigenvalues of $Y$ and let $\hat{v}_1 \in S^{N-1}(1)$ be a unit eigenvector associated with $\lambda_1(Y)$.

**Theorem (Féral–Péché, 2007, Theorem 1.1; Benaych-Georges–Nadakuditi, 2011, Theorems 2.1 and 2.3).** As $N \to \infty$:

1. (Subcritical phase $0 \le \lambda \le 1$.) No outlier eigenvalue detaches from the semicircle bulk, and the leading eigenvector is asymptotically orthogonal to the planted signal:

$$
\lambda_1(Y) \;\xrightarrow{\;\text{a.s.}\;}\; 2,
\qquad
\langle \hat{v}_1, u \rangle^2 \;\xrightarrow{\;\text{a.s.}\;}\; 0.
$$

2. (Supercritical phase $\lambda > 1$.) A single outlier eigenvalue detaches strictly above the semicircle edge $2$, and the leading eigenvector achieves exact nontrivial alignment with $u$:

$$
\lambda_1(Y) \;\xrightarrow{\;\text{a.s.}\;}\; \sqrt{\lambda} + \frac{1}{\sqrt{\lambda}} > 2,
\qquad
\langle \hat{v}_1, u \rangle^2 \;\xrightarrow{\;\text{a.s.}\;}\; 1 - \frac{1}{\lambda} > 0,
$$

while the second eigenvalue remains pinned to the semicircle edge: $\lambda_2(Y) \to 2$ almost surely.

*Proof idea.* By the matrix determinant lemma, $\mu > \lambda_1(W)$ is an eigenvalue of $Y$ if and only if $1 = \theta_N u^\top (\mu I_N - W)^{-1} u$, where $\theta_N = \sqrt{\lambda} \|x^*\|_2^2 / N \to \sqrt{\lambda}$. By rotational invariance and Wigner's semicircle law, $u^\top (\mu I_N - W)^{-1} u \to G_{\mathrm{sc}}(\mu) = \frac{1}{2}(\mu - \sqrt{\mu^2 - 4})$ for $\mu > 2$. Solving $G_{\mathrm{sc}}(\mu) = 1 / \sqrt{\lambda}$ has a solution $\mu > 2$ if and only if $\lambda > 1$, yielding $\mu = \sqrt{\lambda} + \lambda^{-1/2}$; differentiating the secular equation gives the residue $\langle \hat{v}_1, u\rangle^2 \to -1 / (\theta^2 G_{\mathrm{sc}}'(\mu)) = 1 - 1 / \lambda$.

## Depends on

- [Wigner's semicircle law](../../../Probability/high-dimensional-probability/wigner-s-semicircle-law/wigner-semicircle.md): Wigner semicircle law on $[-2, 2]$ for $W \sim \mathrm{GOE}(N)$
- [Stieltjes transform of a probability measure](../../../Probability/high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md): Stieltjes transform $G_{\mathrm{sc}}(z)$ of the semicircle law
- [Bai–Yin theorem](../../../Probability/high-dimensional-probability/operator-norm-of-random-matrices/tendsto-wigner-op-norm-div-sqrt.md): almost-sure convergence $\lambda_1(W) \to 2$

## Proof depends on

- [Wigner's semicircle law](../../../Probability/high-dimensional-probability/wigner-s-semicircle-law/wigner-semicircle.md): convergence of the quadratic form $u^\top (z I - W)^{-1} u$ to $G_{\mathrm{sc}}(z)$
- [Stieltjes transform of a probability measure](../../../Probability/high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md): explicit semicircle Stieltjes transform $G_{\mathrm{sc}}(\mu) = (\mu - \sqrt{\mu^2 - 4})/2$ for $\mu > 2$
- [Bai–Yin theorem](../../../Probability/high-dimensional-probability/operator-norm-of-random-matrices/tendsto-wigner-op-norm-div-sqrt.md): edge control $\lambda_1(W) \to 2$ ensuring $\mu I - W$ is invertible for $\mu > 2$

## Background

- [Low-degree threshold of the spiked Wigner model](../../../Probability/statistical-estimation/minimax-lower-bounds/low-degree-likelihood-ratio-method/spiked-wigner-low-degree-threshold.md): matching low-degree polynomial threshold at $\lambda = 1$ for spiked Wigner detection

## Sources

- D. Féral and S. Péché, "The Largest Eigenvalue of Rank One Deformation of Large Wigner Matrices", *Communications in Mathematical Physics* 272 (2007), 185–228, Theorem 1.1, [doi:10.1007/s00220-007-0209-3](https://doi.org/10.1007/s00220-007-0209-3).
- F. Benaych-Georges and R. R. Nadakuditi, "The eigenvalues and eigenvectors of finite, low rank perturbations of large random matrices", *Advances in Mathematics* 227 (2011), 494–521, Theorems 2.1 and 2.3, [doi:10.1016/j.aim.2011.02.007](https://doi.org/10.1016/j.aim.2011.02.007).
- J. Baik, G. Ben Arous, and S. Péché, "Phase transition of the largest eigenvalue for nonnull complex sample covariance matrices", *The Annals of Probability* 33 (2005), 1643–1697 (complex sample-covariance origin of the BBP transition), [doi:10.1214/009117905000000233](https://doi.org/10.1214/009117905000000233).
