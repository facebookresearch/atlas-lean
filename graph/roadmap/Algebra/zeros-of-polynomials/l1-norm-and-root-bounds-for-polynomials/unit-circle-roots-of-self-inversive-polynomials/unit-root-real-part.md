# The contribution of a unit-circle root inside the disk

For complex numbers $z$ and $\zeta$ with $|z|<1$ and $|\zeta|=1$,

$$
\frac12-\operatorname{Re}\!\left(\frac{z}{z-\zeta}\right)
=\frac{1-|z|^2}{2|z-\zeta|^2}>0.
$$

In particular the real part is strictly less than $1/2$, including at $z=0$.

## Depends on

- [Modulus of a complex number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md)
- [Open unit disc](../../../../Analysis/complex-analysis/geometric-function-theory/riemann-mapping-theorem/unit-disk.md)

## Proof depends on

- [Squared norm of a complex number](../../../../Analysis/complex-analysis/several-complex-variables/pseudoconvex-domains/squared-norm-of-a-complex-number.md)

## Sources

The identity and strict bound are derived here. The identity also follows from Mathlib's
`poissonKernel_eq_re_herglotzRieszKernel` in `Mathlib.Analysis.Complex.Poisson` at center zero.
