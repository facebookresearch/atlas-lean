# Eventual zero counts for the cosine Taylor polynomials

Let

$$P_d(z)=\sum_{n=0}^{d}\frac{(-1)^n}{(2n)!}z^{2n}.$$

For each positive integer $k$ there exists an integer $N$ such that, for every $d\ge N$, the polynomial $P_d$ has exactly $2k$ zeros in the open disc $|z|<\pi k$, counted with multiplicity.

## Depends on

- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md): the truncation index is $d$; the last exponent is $2d$.
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): the count concerns the open disc centered at zero in the complex plane.
- [Multiplicity of a root of $f = w$](../../entire-functions/tur-n-s-three-value-problem/root-mult.md): a zero of order $m$ contributes $m$ to the count.

## Proof depends on

- [Weierstrass M-test: normal convergence implies uniform convergence](../../../sequences-and-series/convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md): on the closed disc of radius $R=\pi k$ the absolute values of the summands are bounded by $R^{2n}/(2n)!$. The ratio of successive bounds tends to zero. The M-test therefore gives uniform convergence to cosine, the sum of this power series.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md): the boundary circle is closed and bounded in the plane, hence compact.
- [A continuous function attains its minimum on a nonempty compact set](../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md): the zeros of cosine are the real points $(j+\tfrac12)\pi$, $j\in\mathbb Z$, all simple. None is on this circle, so the continuous function $|\cos z|$ attains a strictly positive minimum there.
- [Rouché's theorem on a disc](rouche-closed-ball.md): on the circle $|P_d-\cos|$ is eventually less than that minimum. This is the boundary comparison in the proof of Hurwitz’s zero-count theorem. The zeros inside the circle correspond to $-k\le j\le k-1$, giving the stated count.

## Expansion

Attach the cosine-specific inputs used in Example 5.4.7: its power series and its simple zeros at odd half-integer multiples of π. The pinned declarations above give the series, zero locations and derivative.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=142), v1.10 (November 5, 2026), §5.4.3, Example 5.4.7 and Theorem 5.4.6 with proof, printed p. 142.
- Pinned Mathlib: [power series for complex cosine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Series.lean#L69-L73), [all its complex zeros](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Complex.lean#L33-L41), [derivative of cosine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Deriv.lean#L95-L97) and [the sine–cosine square identity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L466-L469).
