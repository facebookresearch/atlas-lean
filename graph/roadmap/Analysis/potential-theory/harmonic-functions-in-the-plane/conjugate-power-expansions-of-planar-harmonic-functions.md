# Conjugate power expansions of planar harmonic functions

Let $U\subseteq\mathbb C$ be open and let $u:U\to\mathbb R$. Then $u$ is harmonic if and only if for each $p\in U$ there are a real number $c_0$ and complex numbers $c_n$ for $n\ge1$ such that

$$u(z)=c_0+\sum_{n=1}^{\infty}\left(c_n(z-p)^n+\overline{c_n}\,\overline{(z-p)}^{\,n}\right)$$

on every closed disc centered at $p$ and contained in $U$, with uniform absolute convergence on each such disc. The coefficients are chosen for the center $p$, not separately for each radius. No harmonic conjugate on all of $U$ is assumed.

## Depends on

- [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md): in the plane this means that $u$ is twice continuously real differentiable and its two pure second partial derivatives sum to zero.
- [Closed Disc](../uniqueness-and-growth-of-harmonic-functions/amr22-problem7040/closed-disc.md): each radius is tested only when the entire closed disc lies in the open set.
- [Extended supremum norm on a set](../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/sup-norm-on.md): uniform absolute convergence means that the partial sums of the absolute values of the displayed summands are uniformly Cauchy on the closed disc. Equivalently, the supremum over that disc of each such tail tends to zero as its lower index tends to infinity, uniformly in the upper index.

## Proof depends on

- [Harmonic functions on simply connected domains are real parts](../exists-differentiable-on-re-eq-of-harmon.md): at a fixed center take the union of all centered open discs contained in $U$. This is a disc or the plane and is simply connected, so a single holomorphic function $h$ with real part $u$ works there.
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md): expand $h$ about $p$. If its coefficients are $a_n$, taking the real part gives $c_0=\operatorname{Re}a_0$ and $c_n=a_n/2$ for $n\ge1$.
- [Cauchy's estimate for the coefficients of the Cauchy power series](../../complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/norm-cauchy-power-series-le.md): for a closed disc of radius $r$ in $U$, choose a larger concentric circle of radius $R$ still in $U$. The coefficients of $h$ satisfy $|a_n|\le M/R^n$ with $M$ a bound for $|h|$ on that circle.
- [Weierstrass M-test: normal convergence implies uniform convergence](../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md): each paired term is then bounded by $M(r/R)^n$. Conversely, uniform convergence bounds the individual paired terms on the larger circle. Their maximum modulus on that circle is $2|c_n|R^n$, so $\sum_{n\ge1}2c_n(z-p)^n$ converges uniformly on the smaller disc by geometric comparison.
- [Locally uniform limits of holomorphic functions are holomorphic](../../complex-analysis/cauchy-theory/locally-uniform-limit-of-holomorphic.md): the ordinary polynomial partial sums of $c_0+2\sum_{n\ge1}c_n(z-p)^n$ therefore have a holomorphic limit locally about $p$.
- [Harmonicity of the real and imaginary parts of a holomorphic function](harmonicity-of-real-and-imaginary-parts.md): the real part of this local limit is the given paired expansion, hence $u$ is harmonic near each center.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=167), v1.10 (November 5, 2026), §7.1, Proposition 7.1.3(ii), printed p. 167; Definition 7.1.1, p. 165, Proposition 7.1.2 and the real-part calculation on p. 166, and Proposition 7.1.3(i), p. 167. For uniform absolute convergence see also [§2.3, discussion preceding Proposition 2.3.4, p. 44](https://www.jirka.org/ca/ca.pdf#page=44).
- Pinned Mathlib: [harmonic functions as real parts on balls](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Harmonic/Analytic.lean#L71-L77), [the complex Taylor expansion on a ball](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/TaylorSeries.lean#L43-L49), and [real analyticity at a harmonic point](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Harmonic/Analytic.lean#L139-L144). Real analyticity alone does not assert the displayed pairing or its converse.
