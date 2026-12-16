# Newton–Puiseux expansion at an algebraic singularity

Let $f$ be a branch of a complex algebraic function satisfying $P(z,f(z))=0$, and let $\zeta$ be a finite singularity of that branch. Choose $\theta\in\mathbb R$. For all sufficiently small $r>0$, remove $\{\zeta+se^{i\theta}:0\le s<r\}$ from the disk $|z-\zeta|<r$. On the resulting domain there are an integer $m\ge1$, an integer $k_0$, coefficients $c_k\in\mathbb C$, and a fixed holomorphic determination $t$ of $(z-\zeta)^{1/m}$ such that

$$
f(z)=\sum_{k\ge k_0}c_k t(z)^k,
$$

with the series locally convergent. If $f$ tends to a finite value at $\zeta$, then a singularity requires $m\ge2$. At a pole one may take $m=1$.

## Depends on

- [Algebraic holomorphic germs](algebraic-holomorphic-germ.md)

## Proof depends on

- [Roots of a polynomial depend continuously on its coefficients](../../../../../Analysis/complex-analysis/zeros-of-polynomials/roots-of-a-polynomial-depend-continuously-on-its-coefficients.md)
- [Local uniformisation of a finite algebraic-root cycle](local-uniformisation-of-a-finite-algebraic-root-cycle.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)

## Proof outline

Replace $P$ by an irreducible factor defining the chosen branch and continue that branch to the indicated slit disc. Continuity of polynomial roots separates the bounded determinations near $\zeta$ into clusters converging to roots of $P(\zeta,\cdot)$; every remaining determination escapes to infinity. For a determination with a finite limit, local uniformisation gives a holomorphic lift, whose convergent power series becomes the displayed fractional expansion after substituting an $m$-th root of $z-\zeta$. For an unbounded determination, put $d=\deg_y P$ and $Q(z,u)=u^dP(z,1/u)$. After reducing the disk so that its punctured part contains no exceptional value of $Q$, apply local uniformisation to $u=1/f$, which tends to $0$; taking the reciprocal introduces only finitely many negative exponents.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009, §VII.7.1, (79)–(80), the root-of-unity and reciprocal-coordinate arguments, Theorem VII.7 and footnote 13, printed pp. 497–498. [Author PDF](https://ac.cs.princeton.edu/home/AC.pdf).
