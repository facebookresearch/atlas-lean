# Geanakoplos–Polemarchakis generic constrained suboptimality of incomplete markets

When the asset market is incomplete, there are $H + 1$ households, $S + 1$ states and $L$ non-numeraire goods with $0 < 2L \le H < SL$, there are at least two assets, and the regularity assumptions hold, then for a generic set of economies every competitive equilibrium is constrained suboptimal.

Let the states, goods, households, assets, return matrix $R$, competitive equilibria, constrained suboptimality, space of economies $E$ and generic sets be those of the [Geanakoplos–Polemarchakis economy with numeraire assets](geanakoplos-polemarchakis-numeraire-asset-economy.md). The assumptions are:

| Label | Assumption |
| --- | --- |
| A1 | each $W^h$ is continuous and quasi-concave on $\mathbb{R}_+^{(S+1)(L+1)}$; the range of $W^h$ can be extended to $\mathbb{R} \cup \{-\infty\}$ |
| A2 | $e^h \gg 0$ |
| A3 | each $W^h$ is monotonic in the numeraire $0(s)$ of every state $s$ |
| A4 | when assets are free there is arbitrage: $R \bar{y} > 0$ for some $\bar{y} \in \mathbb{R}^{A+1}$ |
| D1 | $R$ has full column rank |
| D2 | each $W^h$ is twice continuously differentiable, with $DW^h \gg 0$ and $D^2 W^h$ negative definite on the interior of $\mathbb{R}_+^{(S+1)(L+1)}$ |
| D3 | the closures of the indifference curves of $W^h$ do not meet the boundary of $\mathbb{R}_+^{(S+1)(L+1)}$ |
| S | the asset market is incomplete: $A < S$ |
| CS | every set of $A + 1$ rows of $R$ is linearly independent, and some portfolio $y$ has $r(s) \cdot y \ne 0$ for all $s \in S$ |

**Theorem (Geanakoplos–Polemarchakis, Proposition 5).** Suppose $0 < 2L \le H < SL$, and that A1–A4, D1–D3, S and CS hold. If there are at least two assets ($A + 1 \ge 2$), then there is a generic set $D \subset E$ of economies such that, for every economy $(e, W) \in D$, every competitive equilibrium is constrained suboptimal.

## Depends on

- [Geanakoplos–Polemarchakis economy with numeraire assets](geanakoplos-polemarchakis-numeraire-asset-economy.md)

## Proof depends on

- [Geanakoplos–Polemarchakis economy with numeraire assets](geanakoplos-polemarchakis-numeraire-asset-economy.md)
- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md)

## Expansion

Decomposing generic constrained suboptimality into self-contained steps requires:

- **First-order welfare variation under spot-price feedback:** applying the implicit function theorem at a regular spot equilibrium to differentiate consumer utility via the pecuniary-externality matrix with entries $-\sum_s \pi_{h,s}(x^h(s) - e^h(s)) \cdot dp(s)$ under feasible portfolio perturbations.
- **Full-rank transversality argument:** proving that for generic endowments and utilities, with $0 < 2L \le H < SL$ and at least two assets, the linear map from feasible portfolio reallocations into utility variations $(dW^0, \dots, dW^H)$ has image intersecting the strictly positive orthant $\mathbb{R}_{++}^{H+1}$.

## Sources

- John D. Geanakoplos and Heraklis M. Polemarchakis, "Existence, regularity, and constrained suboptimality of competitive allocations when the asset market is incomplete", in *Uncertainty, Information, and Communication* (Essays in Honor of Kenneth J. Arrow, Vol. 3), Cambridge University Press, 1986, pp. 65–96, [doi:10.1017/CBO9780511983566.007](https://doi.org/10.1017/CBO9780511983566.007); Cowles Foundation Discussion Paper 764 (1985), Section 1 (assumptions A1–A4, D1–D3, S and CS, p. 13) and Section 7.2.2, Proposition 5 (p. 36).
- Oliver D. Hart, "On the optimality of equilibrium when the market structure is incomplete", *Journal of Economic Theory* 11(3):418–443, 1975, [doi:10.1016/0022-0531(75)90028-9](https://doi.org/10.1016/0022-0531(75)90028-9), Section 3 (pp. 422–432).
