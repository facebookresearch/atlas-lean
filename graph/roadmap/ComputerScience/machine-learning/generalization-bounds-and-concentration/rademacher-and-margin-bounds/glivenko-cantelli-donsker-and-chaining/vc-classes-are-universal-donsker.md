# Dudley's central limit theorem for empirical measures on VC classes

For a suitably measurable class of sets with finite VC dimension, the empirical process indexed by the class converges weakly to a Brownian bridge under every probability law, so VC classes are universal Donsker.

Let $(Z, \mathcal{A})$ be a measurable space, $\mathcal{C} \subseteq \mathcal{A}$ a class of sets of finite VC dimension satisfying the measurability conditions of the source (image-admissible Suslin), $P$ any probability measure on $Z$, $P_n = \frac{1}{n}\sum_{i \le n} \delta_{Z_i}$ the empirical measure of an i.i.d. sample, and $\nu_n(C) = \sqrt{n}(P_n(C) - P(C))$ for $C \in \mathcal{C}$.

**Theorem (Dudley).** For every probability measure $P$, $\nu_n$ converges weakly in $\ell^\infty(\mathcal{C})$ (in the sense of outer expectations) to a tight $P$-Brownian bridge $G_P$, the centered Gaussian process with covariance

$$
\mathbb{E}[G_P(C) G_P(D)] = P(C \cap D) - P(C)P(D), \qquad C, D \in \mathcal{C},
$$

with almost surely uniformly continuous paths for the $L_2(P)$ pseudometric $\rho_P(C, D) = P(C \triangle D)^{1/2}$.

## Expansion

Weak convergence in $\ell^\infty(\mathcal{C})$ follows from convergence of finite-dimensional distributions (multivariate central limit theorem) and asymptotic equicontinuity with respect to $\rho_P$. Equicontinuity is obtained by symmetrization and a chaining argument for the Rademacher process using uniform covering numbers of VC classes, $N(\varepsilon, \mathcal{C}, L_2(Q)) \le (K/\varepsilon)^{cV}$ for all $Q$ and $0 < \varepsilon \le 1$, whose entropy integral converges. A good expansion adds pages for weak convergence in $\ell^\infty$ with outer expectations, asymptotic equicontinuity, and the uniform covering bound for VC classes.

## Depends on

- [Donsker's invariance principle](../../../../../Probability/central-limit-theorems/donsker-s-invariance-principle/donsker-invariance-principle.md)
- [Haussler's sphere-packing bound for classes of bounded VC dimension](../../../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/packing-and-one-inclusion-graphs/haussler-sphere-packing-bound.md)

## Proof depends on

- [Dudley's packing bound for classes of bounded VC dimension](../../../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/packing-and-one-inclusion-graphs/dudley-packing-bound-for-vc-classes.md)
- [Dudley's entropy integral bound for empirical Rademacher complexity](../dudley-entropy-integral-for-rademacher-complexity.md)
- [Double-sample symmetrization: ghost samples and coordinate swaps](../../../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/double-sample-symmetrization.md)

## Sources

- R. M. Dudley, *Central limit theorems for empirical measures*, Annals of Probability 6(6) (1978), Section 7, central limit theorem for empirical measures on Vapnik-Chervonenkis classes. <https://doi.org/10.1214/aop/1176995384>
