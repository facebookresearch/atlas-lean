# Nonnegative Taylor coefficients place a modulus maximum at one

Let $f$ be holomorphic on an open neighborhood of the closed unit disc $\{z\in\mathbb C:|z|\le1\}$. Suppose for every integer $n\ge0$ the number $f^{(n)}(0)$ is real and nonnegative; at $n=0$ this means $f(0)\ge0$. Then $f(1)$ is real and

$$|f(z)|\le f(1)\qquad(|z|\le1).$$

Thus $1$ is a point where the maximum modulus is attained.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=200), version 1.10 (November 5, 2026), §8.2.1, Lemma 8.2.2 and its Taylor-series proof, printed p. 200.
- Pinned Mathlib: [a compact set has a closed thickening in any open neighborhood](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Thickening.lean#L425-L430), [Taylor expansion on the interior of a disc](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/TaylorSeries.lean#L43-L49), and [the norm bound for an absolutely convergent sum](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Group/InfiniteSum.lean#L155-L158).
