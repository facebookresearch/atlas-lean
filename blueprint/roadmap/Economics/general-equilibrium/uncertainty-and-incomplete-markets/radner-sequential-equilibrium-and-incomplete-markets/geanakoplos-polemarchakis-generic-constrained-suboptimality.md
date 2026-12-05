# Geanakoplos–Polemarchakis generic constrained suboptimality of incomplete markets

When asset markets are incomplete and there are at least two physical commodities per state, generically every Radner sequential equilibrium is constrained Pareto suboptimal: a planner altering date-0 portfolios and transfers can exploit date-1 spot-price changes to improve every consumer.

Consider a [two-period GEI economy](incomplete-asset-market-gei-economy.md) with numeraire assets, $L \ge 2$ spot goods per state, $|S| \ge 2$ states, $1 \le J < |S|$ linearly independent assets, and $|I| \ge 2$ consumers with smooth, strictly increasing, strictly concave utilities satisfying boundary Inada conditions and strictly positive Gaussian curvature of indifference surfaces.

**Theorem (Citanna–Kajii–Villanacci 1998, Theorem 1; building on Geanakoplos–Polemarchakis 1986).** Fix smooth, strictly increasing, strictly concave, boundary-Inada consumer utilities $(U_i)_{i \in I}$ with strictly positive Gaussian curvature of indifference surfaces and a full-rank numeraire asset payoff matrix $A \in \mathbb{R}^{|S| \times J}$ ($1 \le J < |S|$, $L \ge 2$, $|I| \ge 2$, with date-0 consumption and $|I| \le |S|(L - 1)$). There exists an open, dense, full-Lebesgue-measure subset $\Omega^{\mathrm{sub}} \subseteq \mathbb{R}_{++}^{|I| L(1+|S|)}$ of endowment profiles such that for every $\omega \in \Omega^{\mathrm{sub}}$, every [Radner sequential equilibrium](radner-sequential-equilibrium.md) is **not** [constrained Pareto efficient](constrained-pareto-efficiency-in-gei.md): there exists an arbitrarily small feasible perturbation of date-0 portfolios $d\theta$ ($\sum_i d\theta_i = 0$) and date-0 transfers whose induced date-1 spot-price changes $dp_1$ strictly raise every consumer's utility $dU_i > 0$.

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

- **First-order welfare variation under spot-price feedback:** applying the implicit function theorem at a regular spot equilibrium to differentiate consumer utility via the pecuniary-externality matrix with entries $-\sum_s \pi_{i,s}(x_{i,s}^* - \omega_{i,s}) \cdot dp_s$ under feasible date-0 portfolio and transfer perturbations.
- **Full-rank transversality argument:** proving that for generic endowments (and preferences under the GP/CKV regularity assumptions, with $L \ge 2$, $|I| \ge 2$, and $1 \le J < |S|$), the linear map from feasible date-0 interventions into utility variations $(dU_1, \dots, dU_{|I|})$ has image intersecting the strictly positive orthant $\mathbb{R}_{++}^{|I|}$.

## Sources

- John D. Geanakoplos and Heraklis M. Polemarchakis, "Existence, regularity, and constrained suboptimality of competitive allocations when the asset market is incomplete", in *Uncertainty, Information, and Communication* (Essays in Honor of Kenneth J. Arrow, Vol. 3), Cambridge University Press, 1986, pp. 65–96, [doi:10.1017/CBO9780511983566.007](https://doi.org/10.1017/CBO9780511983566.007), Section 5 (Theorem on Generic Constrained Suboptimality, pp. 83–93).
- Alessandro Citanna, Atsushi Kajii, and Antonio Villanacci, "Constrained suboptimality in incomplete markets: a general approach and two applications", *Economic Theory* 11(3):495–521, 1998, [doi:10.1007/s001990050199](https://doi.org/10.1007/s001990050199), Section 3 (Theorem 1, pp. 503–511).
- Oliver D. Hart, "On the optimality of equilibrium when the market structure is incomplete", *Journal of Economic Theory* 11(3):418–443, 1975, [doi:10.1016/0022-0531(75)90028-9](https://doi.org/10.1016/0022-0531(75)90028-9), Section 3 (pp. 422–432).
