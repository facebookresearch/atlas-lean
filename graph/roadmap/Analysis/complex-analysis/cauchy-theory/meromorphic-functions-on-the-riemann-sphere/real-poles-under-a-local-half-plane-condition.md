# Real poles under a local half-plane condition

Let $t\in\mathbb R$ and $R>0$. Suppose $F$ is holomorphic on $0<|z-t|<R$, has a pole at $t$, and satisfies $\operatorname{Im}F(z)\ge0$ whenever $|z-t|<R$ and $\operatorname{Im}z>0$. Then the pole is simple and its residue is a strictly negative real number. Equivalently there is a $c>0$ such that $F(z)-c/(t-z)$ extends holomorphically across $t$. No symmetry assumption on the lower half of the disc is needed.

## Depends on

- [Holomorphic function](../cauchy-riemann-equations/holomorphic-function.md)
- [Closed upper half-plane](../../geometric-function-theory/loewner-equation/basic-objects-of-the-chordal-loewner-equation/closed-upper-half-plane.md)
- [Isolated singularities and poles](../isolated-singularities-laurent-series-and-residues/isolated-singularities/isolated-singularity-and-its-types.md)
- [Residue at a point](../isolated-singularities-laurent-series-and-residues/residue-theorem/residue.md)
- [Pole multiplicity](../../../special-functions/elliptic-functions/pole-sets-and-elliptic-order-of-meromorphic-elli/pole-multiplicity.md)

## Proof depends on

- [Laurent expansion on an annulus](../isolated-singularities-laurent-series-and-residues/laurent-expansion.md)
- At a pole of order $m$ the Laurent series starts with $a(z-t)^{-m}$ for $a\ne0$. After removing all negative powers the remainder extends holomorphically.
- The imaginary part is continuous. The sine is nonnegative on no interval of length greater than $\pi$.

## Expansion

Check the sign convention for the residue. Take the leading Laurent coefficient along all rays of argument $0<\theta<\pi$. Determine its argument using the entire interval of angles, not just the vertical ray.

## Sources

- O. Holtz and M. Tyaglov, *Structured matrices, continued fractions, and root localization of polynomials*, DOI 10.1137/090781127, for the rational setting with the opposite sign. The local assertion follows from the Laurent expansion.
