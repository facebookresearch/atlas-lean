# Gine-Zinn characterization of Donsker classes via symmetrization

A class is $P$-Donsker exactly when it is $P$-pre-Gaussian and its Rademacher-symmetrized empirical process is asymptotically equicontinuous, so symmetrization transfers weak convergence in both directions.

Let $F$ be a pointwise measurable class of measurable functions (there is a countable $G \subseteq F$ such that every $f \in F$ is a pointwise limit of a sequence in $G$) with a $P$-square-integrable envelope, let $\varepsilon_1, \varepsilon_2, \dots$ be i.i.d. Rademacher signs independent of the i.i.d. sample $Z_1, Z_2, \dots \sim P$, and let $\rho_P(f,g) = (\operatorname{Var}_P(f - g))^{1/2}$. $F$ is $P$-pre-Gaussian if the centered Gaussian process with covariance $\operatorname{Cov}_P(f,g)$ has a version that is bounded and $\rho_P$-uniformly continuous on $F$.

**Theorem (Gine-Zinn).** $F$ is $P$-Donsker if and only if $(F, \rho_P)$ is totally bounded, $F$ is $P$-pre-Gaussian, and the centered symmetrized process is asymptotically equicontinuous: for every $\eta > 0$,

$$
\lim_{\delta \downarrow 0}\limsup_{n \to \infty}\Pr\Big( \sup_{\rho_P(f,g) < \delta}\Big| \frac{1}{\sqrt n}\sum_{i=1}^{n}\varepsilon_i\big((f - g)(Z_i) - P(f - g)\big) \Big| > \eta \Big) = 0 .
$$

Moreover the Donsker property of $F$ is equivalent to that of the centered symmetrized empirical process, and the bounded and compact laws of the iterated logarithm admit parallel characterizations.

## Expansion

The symmetrization inequalities compare tail probabilities of the empirical process with those of the Rademacher process up to constants and shifts, in both directions, using desymmetrization for centered classes. Given convergence of the finite-dimensional distributions, weak convergence in $\ell^\infty(F)$ is equivalent to total boundedness plus asymptotic equicontinuity, which then transfers between the two processes; pre-Gaussianity identifies the limit. A good expansion adds pages for the symmetrization and desymmetrization inequalities and the characterization of weak convergence in $\ell^\infty$ by asymptotic equicontinuity.

## Depends on

- [Dudley's central limit theorem for empirical measures on VC classes](vc-classes-are-universal-donsker.md)
- [Empirical Rademacher complexity](../../rademacher-complexity/rademacher-complexity.md)

## Proof depends on

- [Double-sample symmetrization: ghost samples and coordinate swaps](../../../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/double-sample-symmetrization.md)
- [Dudley's central limit theorem for empirical measures on VC classes](vc-classes-are-universal-donsker.md)

## Sources

- Evarist Gine, Joel Zinn, *Some limit theorems for empirical processes*, Annals of Probability 12(4) (1984), Section 2 and Section 5 (characterization of Donsker classes via Rademacher processes). <https://doi.org/10.1214/aop/1176993138>
