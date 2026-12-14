# Newton–Puiseux expansion at an algebraic singularity

Let $f$ be a branch of a complex algebraic function satisfying $P(z,f(z))=0$, and let $\zeta$ be a finite singularity of that branch. On a sufficiently small circular neighbourhood of $\zeta$ slit along a ray from $\zeta$, there are an integer $m\ge1$, an integer $k_0$, coefficients $c_k\in\mathbb C$, and a fixed holomorphic determination $t$ of $(z-\zeta)^{1/m}$ such that

$$
f(z)=\sum_{k\ge k_0}c_k t(z)^k,
$$

with the series locally convergent. If $f$ tends to a finite value at $\zeta$, then a singularity requires $m\ge2$. At a pole one may take $m=1$.

## Depends on

- [Algebraic holomorphic germs](algebraic-holomorphic-germ.md)

## Proof depends on

- [Local uniformisation of a finite algebraic-root cycle](local-uniformisation-of-a-finite-algebraic-root-cycle.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)

## Proof outline

For a branch tending to a finite value, apply local uniformisation and expand the holomorphic lift in its convergent power series, then substitute $t=(z-\zeta)^{1/m}$. For a branch tending to infinity, apply the same argument to the reciprocal coordinate $u=1/f$; inversion produces the finitely many negative exponents.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009, §VII.7.1, (79)–(80), the root-of-unity and reciprocal-coordinate arguments, Theorem VII.7 and footnote 13, printed pp. 497–498. [Author PDF](https://ac.cs.princeton.edu/home/AC.pdf).
