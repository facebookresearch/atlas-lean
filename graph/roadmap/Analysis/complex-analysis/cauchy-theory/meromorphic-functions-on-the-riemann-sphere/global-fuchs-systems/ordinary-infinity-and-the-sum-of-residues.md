# A Fuchs system is ordinary at infinity exactly when its finite residue matrices sum to zero

For a Fuchs system $w^{\prime}=A(z)w$ let $R_1,\ldots,R_k$ denote the residue matrices at its distinct finite poles. Its transformed coefficient in the reciprocal coordinate extends holomorphically to $\zeta=0$ if and only if

$$\sum_{j=1}^{k}R_j=0.$$

In particular, a Fuchs system with $A$ not identically zero has at least two singular points **counting infinity**. The cancellation concerns the matrices themselves, not just their traces.

## Depends on

- [Fuchs system on the Riemann sphere in a fixed frame](fuchs-system-in-a-fixed-frame.md)
- [Residue of a function at a point](../../isolated-singularities-laurent-series-and-residues/residue-theorem/residue.md)
- [Chart Infty](../../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/the-riemann-sphere/chart-infty.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [The coefficient matrix of a Fuchs system is the sum of its finite simple principal parts](coefficient-matrix-from-finite-residues.md): substitute the residue expansion in the reciprocal chart. If there are no finite poles the coefficient is identically zero; if there is precisely one, its residue matrix is nonzero.
- [Simple-pole test in the reciprocal coordinate for a linear system](coefficient-of-the-system-in-the-infinity-chart.md): the transformed coefficient is $-\zeta^{-1}\sum_j R_j/(1-a_j\zeta)$. The finite sum multiplying $-1/\zeta$ is holomorphic near zero with value $\sum_j R_j$. Thus the pole is removable exactly when that value vanishes. A single finite pole of a nonzero system therefore forces a second singular point at infinity.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=149), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §4.4, p. 139, the two assertions immediately following Lemma 4.14 on p. 138. Here “regular at infinity” means ordinary at infinity, not merely regular singular.
