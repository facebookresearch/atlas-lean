# Summability of shifted inverse powers on a complex lattice

Let $\omega_1,\omega_2\in\mathbb C$ be linearly independent over $\mathbb R$ and set $\Lambda=\mathbb Z\omega_1+\mathbb Z\omega_2$. For every $x\in\mathbb C$ and every integer $k\ge 3$, the sum

$$
S_k(x)=\sum_{\lambda\in\Lambda}\frac{1}{(\lambda-x)^k}
$$

converges in the sense that the finite partial sums, ordered by inclusion of the finite subsets of $\Lambda$, tend to $S_k(x)$. When $x\in\Lambda$, the summand at $\lambda=x$ is defined to be zero.

## Sources

- Mathlib, [`PeriodPair.sumInvPow` and `PeriodPair.hasSum_sumInvPow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Elliptic/Weierstrass.lean#L605-L611 "PeriodPair.hasSum_sumInvPow").
