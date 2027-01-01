# Focal pairs from the exterior Cauchy transform of ellipses

Let $\mu$ be a finite linear combination, with real or complex weights, of uniform **probability area** measures on closed filled ellipses of positive area in the complex plane. Disks are allowed. The ellipses need not be disjoint. The measured object is just the germ at infinity of the exterior Cauchy transform

$$
 C_\mu(z)=\int\frac{d\mu(\zeta)}{z-\zeta}.
$$

Group the nondisks by their unordered pair of distinct foci $\{a,b\}$ and sum their weights to obtain $M_{ab}$. Group the disks by center $d$ and sum their weights to obtain $m_d$. Discard all groups with zero total. The germ determines **exactly** the resulting two lists of keys and masses. In particular it determines which foci are paired even if several nonzero groups share one focus. Disk centers may coincide with a focus or an ellipse center. There is no determination of semiaxes within a confocal family, disk radii, or the individual terms making up any one group. Two such configurations have the same exterior germ if and only if the two grouped lists agree. This is a statement about exact exterior data, not about the values of the area integral inside the ellipses.

For a nondisk pair put $c=(a+b)/2$, $h=(b-a)/2$, and let $S_{ab}(z)$ be the germ of $\sqrt{(z-a)(z-b)}$ with $S_{ab}(z)/(z-c)\to1$ at infinity. The contribution of its group is $2M_{ab}(z-c-S_{ab}(z))/h^2$. A disk group contributes $m_d/(z-d)$. A double change of branch about $a$ and $b$ recovers $M_{ab}$ without mixing in any other pair.

## Depends on

- [Holomorphic function element](holomorphic-function-element.md): the input is the analytic germ of $C_\mu$ at infinity; agreement for all sufficiently large $|z|$ suffices.
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): $C_\mu(z)$ is the integral of $\zeta\mapsto 1/(z-\zeta)$; each lamina's area measure is divided by its own area before multiplication by its weight, so the weights are total masses.
- [Focus–directrix property of the ellipse](../../../../Geometry/euclidean-geometry/circles-and-conics/conics/ellipse-focus-directrix.md): supplies a general ellipse in the plane, with arbitrary center, axis direction and semiaxes, and its two foci.
- [Open Bernstein ellipse](../../../approximation-theory/chebyshev-series-and-interpolation/bernstein-ellipse.md): the confocal ellipses with foci $\pm1$, of which the ellipses with foci $a,b$ are images under a similarity.

## Proof depends on

- [Laurent expansion on an annulus](../../cauchy-theory/isolated-singularities-laurent-series-and-residues/laurent-expansion.md): expands the Cauchy transform of one filled ellipse at infinity through its central area moments.
- [Closed form of the Catalan generating function](../../../../Combinatorics/catalan-numbers-lattice-paths/catalan-numbers/catalan-numbers/catalan-generating-function-sqrt.md): sums that moment series to the closed form $2M_{ab}(z-c-S_{ab}(z))/h^2$.
- [Analytic continuation along a curve](analytic-continuation-along-a-curve.md): continues the radicals $S_{ab}$ along loops about the foci, where each changes sign exactly at its own endpoints.
- [Uniqueness of analytic continuation along a fixed curve](uniqueness-along-a-fixed-curve.md): the double change of branch isolates each focal pair's mass, and comparing two representations gives the identifiability claim.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=234), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.3.4, (6.3.10), printed p. 224, and Remark 6.3.3(b), printed p. 226, for parametrization of the confocal ellipses and its complex-coordinate form. The area moment and Cauchy-transform formulas, two-loop extraction of a focal pair’s mass, disk recovery and exact equivalence of configurations are deductions here.
