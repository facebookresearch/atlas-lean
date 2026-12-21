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
- [Full row rank of the asset-transfer welfare matrix gives constrained suboptimality](full-row-rank-welfare-matrix-gives-constrained-suboptimality.md)

## Expansion

Decomposing generic constrained suboptimality into self-contained steps requires, besides the [full row rank lemma](full-row-rank-welfare-matrix-gives-constrained-suboptimality.md):

- **Strong regularity:** under A1–A4 and D1–D3, a generic set of economies on which the set of competitive equilibria is finite and a continuously differentiable function of $(e, W)$, and the spot market competitive equilibrium at each equilibrium portfolio allocation is, locally, a continuously differentiable function of the portfolio allocation (Proposition 3, p. 82, proved on pp. 83–84 by showing that the Jacobian $D_p \hat z$ of aggregate non-numeraire excess demand, with portfolios fixed, is generically invertible). This supplies the maps the lemma assumes.
- **Utility effects of transfers:** at such an equilibrium, the implicit function theorem gives $dp = -(D_p \hat z)^{-1} (D_y \hat z)\, dy$, and the envelope theorem gives $dW^h = \nabla^h \cdot R\, dy^h - \nabla^h \cdot (\hat z^h \times D_y p)$, where $\nabla^h$ is the vector over states of household $h$'s marginal utility of the numeraire divided by its marginal utility of income $\mu^h$, and $\hat z^h$ is its non-numeraire excess demand; so the lemma's matrix splits as $\mathcal{A} = T + P$, a direct transfer effect $T$ and a spot-price effect $P$ (pp. 85–87, equations (i)–(iii); the source writes this for separable utilities $W^h(x) = \sum_{s \in S} \pi^h(s) U^h(x(s); s)$, for ease of notation, p. 86).
- **Genericity of full row rank:** for $0 < 2L \le H < SL$ and at least two assets, under A1–A4, D1–D3, S and CS, a generic set $D$ of regular and strongly regular economies at whose equilibria the spot-price changes of the $H + 1$ transfers of the proof stay linearly independent on any $SL$ coordinates, and, for every $r \in S^H$, the weighted sum $\sum_{h \in H} r^h \nabla^h(s) \hat z^h(s)$ can be perturbed freely in at least $S$ states without changing aggregate excess demand, its derivative $D_p \hat z$ or the income effects $V^h$, the extra non-numeraire consumption in each state from an extra unit of that state's income (conditions (1) and (2), p. 89, established on pp. 90–93; condition (2) is printed with $V^h(s)$ in place of $\nabla^h(s)$, while the text after it and the proof on p. 90 use $\nabla^h$); then a transversality argument on $(\eta, r) \mapsto (f(\eta), r' \mathcal{A})$, with $r$ on the sphere $S^H$, showing that $r' \mathcal{A} = 0$ has no solution at any equilibrium of an economy in a generic subset of $D$, so that $\mathcal{A}$ has full row rank (p. 90).

## Remarks

The source's claims beyond the statement above. With at least three assets ($A + 1 \ge 3$), the conclusion holds even if the reallocation of assets must satisfy each household's asset budget constraint at the equilibrium asset prices (Proposition 5, p. 89, and p. 90). Under S, A1–A4 and D1–D3 alone, for a generic set of economies every competitive equilibrium is suboptimal: some commodity allocation gives every household at least its equilibrium utility and some household more (Proposition 4, p. 85; definition, p. 71). Constrained optimality is possible in some nongeneric cases, in which $r = (1, \dots, 1)$ solves $r' \mathcal{A} = 0$: complete asset markets (where every competitive equilibrium is Pareto optimal, hence constrained optimal), no trade at the equilibrium, and income effects $V^h$ equal for all households; the source also names identical homothetic von Neumann–Morgenstern utilities as a case to consider (Section 7.2.1, pp. 87–88).

## Sources

- John D. Geanakoplos and Heraklis M. Polemarchakis, "Existence, regularity, and constrained suboptimality of competitive allocations when the asset market is incomplete", in *Uncertainty, Information, and Communication* (Essays in Honor of Kenneth J. Arrow, Vol. 3), Cambridge University Press, 1986, pp. 65–95, [doi:10.1017/CBO9780511983566.007](https://doi.org/10.1017/CBO9780511983566.007), reprinted as Cowles Foundation Paper 652; author's copy: <https://campuspress.yale.edu/johngeanakoplos/files/2017/07/10.-Existence-Regularity-and-Constrained-Suboptimality-of-Competitive-Allocations-when-the-Asset-1986-ww3e4s.pdf>. Section 1, assumptions A1–A4, D1–D3, S and CS (p. 73) and constrained suboptimality (p. 71); Section 6, Proposition 3 (p. 82); Section 7 (pp. 84–85); Section 7.2 (pp. 86–88); Section 7.2.2, Proposition 5 and its proof (pp. 89–93).
- Oliver D. Hart, "On the optimality of equilibrium when the market structure is incomplete", *Journal of Economic Theory* 11(3):418–443, 1975, [doi:10.1016/0022-0531(75)90028-9](https://doi.org/10.1016/0022-0531(75)90028-9), Section 3 (pp. 422–432) (not read; unverified).
