# Geanakoplos–Polemarchakis generic constrained suboptimality of incomplete markets

When the asset market is incomplete, there are enough households relative to goods, and there are at least two assets, then for a generic set of economies every competitive equilibrium is constrained suboptimal: some reallocation of assets alone, with spot prices and allocations adjusting to maintain equilibrium, is a Pareto improvement.

Consider the economy of Geanakoplos and Polemarchakis: households $h = 0, 1, \dots, H$; states $s = 0, 1, \dots, S$; in each state the goods $\ell = 0, 1, \dots, L$, good $0$ being the numeraire; consumption $x \in \mathbb{R}_+^{(S+1)(L+1)}$; and assets traded before the state is known, each paying in units of the numeraire good in every state, after which the goods are traded on spot markets in the realized state. An economy $(e, W)$ is given by the households' endowments $e$ and utilities $W$.

**Theorem (Geanakoplos–Polemarchakis, Proposition 5).** Suppose $0 < 2L \le H < SL$. If the asset market is incomplete, then for every economy $(e, W)$ in a generic set $D$ of endowments and utilities, all competitive equilibria are [constrained suboptimal](constrained-pareto-efficiency-in-gei.md), as long as there are at least two assets.

Unlike complete markets (where pecuniary price effects cancel across consumers with equalized marginal rates of substitution), incomplete markets leave consumers with distinct shadow state-price vectors $\pi_i \neq \pi_j$, turning spot-price adjustments into non-redundant risk-sharing instruments.

## Depends on

- [Radner equilibrium of plans, prices, and price expectations](radner-sequential-equilibrium.md)
- [Constrained Pareto efficiency in incomplete-markets economies](constrained-pareto-efficiency-in-gei.md)
- [No-arbitrage and non-unique state prices under market incompleteness](no-arbitrage-and-non-unique-state-prices-under-incompleteness.md)

## Proof depends on

- [No-arbitrage and non-unique state prices under market incompleteness](no-arbitrage-and-non-unique-state-prices-under-incompleteness.md)
- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md)

## Expansion

Decomposing generic constrained suboptimality into self-contained steps requires:

- **First-order welfare variation under spot-price feedback:** applying the implicit function theorem at a regular spot equilibrium to differentiate consumer utility via the pecuniary-externality matrix with entries $-\sum_s \pi_{i,s}(x_{i,s}^* - \omega_{i,s}) \cdot dp_s$ under feasible portfolio perturbations.
- **Full-rank transversality argument:** proving that for generic endowments and utilities, with $0 < 2L \le H < SL$ and at least two assets, the linear map from feasible portfolio reallocations into utility variations $(dU_1, \dots, dU_{|I|})$ has image intersecting the strictly positive orthant $\mathbb{R}_{++}^{|I|}$.

## Sources

- John D. Geanakoplos and Heraklis M. Polemarchakis, "Existence, regularity, and constrained suboptimality of competitive allocations when the asset market is incomplete", in *Uncertainty, Information, and Communication* (Essays in Honor of Kenneth J. Arrow, Vol. 3), Cambridge University Press, 1986, pp. 65–96, [doi:10.1017/CBO9780511983566.007](https://doi.org/10.1017/CBO9780511983566.007); Cowles Foundation Discussion Paper 764 (1985), Section 7.2.2, Proposition 5.
- Oliver D. Hart, "On the optimality of equilibrium when the market structure is incomplete", *Journal of Economic Theory* 11(3):418–443, 1975, [doi:10.1016/0022-0531(75)90028-9](https://doi.org/10.1016/0022-0531(75)90028-9), Section 3 (pp. 422–432).
