# Two-period general equilibrium economy with incomplete asset markets

A two-period General Equilibrium with Incomplete markets (GEI) economy augments date-0 and state-contingent date-1 spot commodity markets with $J \le |S|$ financial assets whose payoffs may span only a proper subspace of state-contingent wealth transfers.

Let $(I, L, S, (X_i, U_i, \omega_i)_{i \in I})$ be a [date-event contingent-commodity exchange economy](../arrow-debreu-contingent-claims/date-event-tree-and-contingent-commodities.md) with node set $\{0\} \cup S$, $|S| \ge 2$ date-1 states and $L \ge 1$ spot commodities per state. Add $J$ assets with $1 \le J \le |S|$:

- **Numeraire assets:** each asset $j \in \{1, \dots, J\}$ delivers $A_{s,j} \in \mathbb{R}$ units of good $1$ in state $s$, giving state-value payoff $V_{s,j}(p_1) = p_{s,1} A_{s,j}$.
- **General real assets:** each asset $j$ delivers a physical bundle $A_{s,j} \in \mathbb{R}^L$ in state $s$, giving state-value payoff $V_{s,j}(p_1) = p_s \cdot A_{s,j}$ at date-1 spot prices $p_1 = (p_s)_{s \in S}$ where each $p_s \in \mathbb{R}_+^L \setminus \{0\}$.

Let $V(p_1) \in \mathbb{R}^{|S| \times J}$ be the asset payoff matrix. Given date-0 asset prices $q \in \mathbb{R}^J$ and spot prices $(p_0, p_1)$, consumer $i$ chooses $(x_i, \theta_i) \in X_i \times \mathbb{R}^J$ subject to sequential budget constraints

$$
p_0 \cdot (x_{i,0} - \omega_{i,0}) + q \cdot \theta_i \le 0, \qquad p_s \cdot (x_{i,s} - \omega_{i,s}) \le \sum_{j=1}^{J} V_{s,j}(p_1) \theta_{i,j} \quad (s \in S).
$$

Asset markets are **incomplete** at $p_1$ whenever $\operatorname{rank}(V(p_1)) < |S|$ (in particular, at every $p_1$ when $J < |S|$, and at singular prices when $J = |S|$ and $V(p_1)$ drops rank).

## Depends on

- [Date-event contingent-commodity exchange economy](../arrow-debreu-contingent-claims/date-event-tree-and-contingent-commodities.md)

## Proof depends on

None.

## Sources

- Roy Radner, "Existence of Equilibrium of Plans, Prices, and Price Expectations in a Sequence of Markets", *Econometrica* 40(2):289–303, 1972, [doi:10.2307/1909407](https://doi.org/10.2307/1909407), Sections 2–3 (pp. 290–294).
- Darrell Duffie and Wayne Shafer, "Equilibrium in incomplete markets: I. A basic model of generic existence", *Journal of Mathematical Economics* 14(3):285–300, 1985, [doi:10.1016/0304-4068(85)90004-7](https://doi.org/10.1016/0304-4068(85)90004-7), Section 1 (pp. 285–288).
- John D. Geanakoplos and Heraklis M. Polemarchakis, "Existence, regularity, and constrained suboptimality of competitive allocations when the asset market is incomplete", in *Uncertainty, Information, and Communication* (Essays in Honor of Kenneth J. Arrow, Vol. 3), Cambridge University Press, 1986, pp. 65–96, [doi:10.1017/CBO9780511983566.007](https://doi.org/10.1017/CBO9780511983566.007), Section 1 (pp. 66–70).
