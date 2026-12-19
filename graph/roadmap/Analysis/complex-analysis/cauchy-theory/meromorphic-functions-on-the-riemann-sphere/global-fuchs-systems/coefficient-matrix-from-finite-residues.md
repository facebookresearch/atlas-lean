# The coefficient matrix of a Fuchs system is the sum of its finite simple principal parts

Let $w^{\prime}=A(z)w$ be a Fuchs system on the Riemann sphere, in a fixed frame, and let $a_1,\ldots,a_k$ be the distinct finite poles of the coefficient. For each pole define the residue matrix entry by entry by $R_j=\lim_{z\to a_j}(z-a_j)A(z)$. Then for every finite $z$ outside those poles,

$$A(z)=\sum_{j=1}^{k}\frac{R_j}{z-a_j}.$$

There is no additional polynomial or constant matrix term. Nothing here assigns a value to $A$ at a pole or asserts that its residue matrices commute.

## Depends on

- [Fuchs system on the Riemann sphere in a fixed frame](fuchs-system-in-a-fixed-frame.md)
- [Residue of a function at a point](../../isolated-singularities-laurent-series-and-residues/residue-theorem/residue.md)
- [Principal part with finitely many coefficients](../../../entire-functions/mittag-leffler-theorem/principal-part.md)
- [Chart Infty](../../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/the-riemann-sphere/chart-infty.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Laurent expansion on an annulus](../../isolated-singularities-laurent-series-and-residues/laurent-expansion.md): at a finite pole each entry has only its $(z-a_j)^{-1}$ term in the principal part. Its coefficient is the stated limit, so subtracting the displayed sum removes all finite poles.
- [Simple-pole test in the reciprocal coordinate for a linear system](coefficient-of-the-system-in-the-infinity-chart.md): the original coefficient tends to zero at infinity; each of the finitely many subtracted fractions also tends to zero.
- [An entire function of sublinear growth is constant](../../../entire-functions/liouville-type-theorems/exists-const-of-differentiable-of-tendst.md): the difference after filling its removable singularities is entrywise entire and tends to zero. In particular it has sublinear growth, so Liouville’s theorem makes each entry constant; its limit makes the constant zero.

## Related topics

- [Meromorphic functions on the Riemann sphere are rational](../exists-polynomial-eventually-eq-div.md): this gives scalar rationality for a function meromorphic on the sphere, rather than the residue matrices and absence of a polynomial part.
- [Partial fraction decomposition over $\mathbb{C}$](../../../../../Algebra/polynomials/partial-fraction-decomposition/rat-func-partial-fractions-complex.md): algebraic partial fractions start with a rational function and allow a polynomial part and higher-order denominators.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=149), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §4.4, Lemma 4.14, (4.114) and proof, p. 138. Pinned Mathlib gives [Liouville’s theorem with a prescribed limit at infinity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Liouville.lean#L138 "Differentiable.eq_const_of_tendsto_cocompact").
