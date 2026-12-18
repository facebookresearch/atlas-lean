# Coefficient growth from continuation along the positive real axis

Let $F$ be holomorphic on a neighbourhood of $0$ in $\mathbb C$, with Taylor expansion $F(z)=\sum_{n\ge 0}a_nz^n$ at $0$ whose coefficients are nonnegative reals, and let $R\in[0,\infty]$ be the radius of convergence of this series. Let $d_+$ be the supremum in $[0,\infty]$ of all $s>0$ for which some holomorphic function on an open subset of $\mathbb C$ containing the real interval $[0,s)$ agrees with $F$ on a neighbourhood of $0$. Then $d_+=R$, and $\limsup_{n\to\infty}|a_n|^{1/n}=d_+^{-1}$, with $d_+^{-1}=0$ if $d_+=\infty$.

## Proof depends on

- [Coefficient growth from the radius of disc continuation](exponential-growth-formula-disc.md)
- [The continuation radius of a holomorphic function at 0 is its Taylor radius](continuation-radius-taylor-radius.md)
- [Pringsheim's theorem for nonnegative Taylor coefficients](pringsheim.md)
- [Identity theorem for holomorphic maps](../../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/holomorphic-identity-on-connected-comple.md): used on the connected component containing $[0,R)$ of the part of a continuation's domain in $|z|<R$.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IV.3.2, nonnegative-coefficient clause and proof of Theorem IV.7, p. 244; §IV.3.1, uniqueness of analytic continuation, p. 239, and Theorem IV.6, pp. 240–242](https://ac.cs.princeton.edu/home/AC.pdf).
