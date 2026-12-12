# Chew–Karni–Safra risk aversion under rank-dependent utility

Chew, Karni and Safra showed that a rank-dependent maximizer dislikes every mean-preserving spread exactly when utility is concave and the decumulative weighting function is convex.

**Setting.** Fix $a < b$ and evaluate lotteries with finite support in $[a,b]$ by the rank-dependent functional $V$ with differentiable strictly increasing $u \colon [a,b] \to \mathbb{R}$ and differentiable strictly increasing $w \colon [0,1] \to [0,1]$, $w(0) = 0$, $w(1) = 1$. The functional is *strongly risk averse* if $V(p) \ge V(q)$ whenever $q$ differs from $p$ by mean-preserving spreads.

**Theorem (Chew, Karni and Safra 1987).** $V$ is strongly risk averse if and only if $u$ is concave and $w$ is convex.

**Remarks.** In the equivalent cumulative form with weighting $g(s) = 1 - w(1-s)$, the condition reads $u$ and $g$ concave. Convexity of $w$ expresses pessimism: decumulative probabilities of good outcomes are underweighted.

## Depends on

- [Rank-dependent utility functional](rank-dependent-utility-functional.md)
- [Mean-preserving spread](mean-preserving-spread.md)

## Proof depends on

- [Rank-dependent utility functional](rank-dependent-utility-functional.md)
- [Mean-preserving spread](mean-preserving-spread.md)
- [Quiggin anticipated (rank-dependent) utility](quiggin-anticipated-utility.md)

## Expansion

- Sufficiency: write $V$ as an expected utility under a distorted distribution and show that a convex $w$ and concave $u$ make every elementary mean-preserving spread weakly lower $V$.
- Necessity of concave $u$: use spreads in a shrinking block of ranks around a point where $w' > 0$, so that relative weights approach relative probabilities.
- Necessity of convex $w$: use two-point spreads near a point where $u' > 0$; with the linear approximation of $u$ there they reduce to the Yaari condition.

## Sources

- [Chew, S. H., Karni, E. and Safra, Z. (1987). Risk aversion in the theory of expected utility with rank dependent probabilities. Journal of Economic Theory 42, 370-381.](https://doi.org/10.1016/0022-0531(87)90093-7)
