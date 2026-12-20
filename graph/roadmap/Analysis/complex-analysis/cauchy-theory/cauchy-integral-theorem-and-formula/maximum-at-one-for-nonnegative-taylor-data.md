# Nonnegative Taylor coefficients place a modulus maximum at one

Let $f$ be holomorphic on an open neighborhood of the closed unit disc $\{z\in\mathbb C:|z|\le1\}$. Suppose for every integer $n\ge0$ the number $f^{(n)}(0)$ is real and nonnegative; at $n=0$ this means $f(0)\ge0$. Then $f(1)$ is real and

$$|f(z)|\le f(1)\qquad(|z|\le1).$$

Thus $1$ is a point where the maximum modulus is attained.

## Depends on

- [Open unit disc](../../geometric-function-theory/riemann-mapping-theorem/unit-disk.md): the hypothesis requires a neighborhood of the *closed* disc, including the unit circle.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): use complex derivatives at the origin, including the value itself at order zero.

## Proof depends on

- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md): the closed unit disc is compact. Its open neighborhood therefore contains a closed concentric disc of radius $R>1$, so that the point $1$ is interior to the larger disc.
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](differentiable-on-has-f-power-series-on-ball.md): expand at zero on that larger disc. The expansion represents $f$ both at $z$ and at $1$, even for $|z|=1$.
- [The divided differences at the base point are the Taylor coefficients](../isolated-singularities-laurent-series-and-residues/isolated-singularities/iterate-dslope-self.md): the Taylor coefficients $c_n=f^{(n)}(0)/n!$ are nonnegative reals. Consequently the coefficient sum $\sum_n c_n$ is real and equals $f(1)$.
- [Normed vector space](../../../banach-spaces/normed-spaces/normed-space.md): for each finite partial sum the triangle inequality gives $|\sum_{n=0}^N c_nz^n|\le\sum_{n=0}^N c_n|z|^n\le\sum_{n=0}^N c_n$. Passing to limits gives the estimate.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=200), version 1.10 (November 5, 2026), §8.2.1, Lemma 8.2.2 and its Taylor-series proof, printed p. 200.
- Pinned Mathlib: [a compact set has a closed thickening in any open neighborhood](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Thickening.lean#L425-L430), [Taylor expansion on the interior of a disc](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/TaylorSeries.lean#L43-L49), and [the norm bound for an absolutely convergent sum](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Group/InfiniteSum.lean#L155-L158).
