# Arrow securities equivalence with contingent-claims equilibrium

In an economy with $|S|$ states and $L$ physical goods per state, trading $|S|$ pure state-contingent Arrow securities before state realization followed by $L$ spot commodity markets in each state supports the exact same equilibrium allocations as $L|S|$ complete Arrow–Debreu contingent markets.

Consider Arrow's (1964) one-period [contingent-commodity exchange economy](date-event-tree-and-contingent-commodities.md), the one with node set $\mathcal{N} = S$ (no date-0 good), $|S| \ge 1$ states of nature, $L \ge 1$ commodities per state and consumption sets $X_i = \mathbb{R}_+^{L|S|}$. In a **sequential Arrow-securities economy**, agents first trade $|S|$ pure Arrow securities at strictly positive prices $q = (q_s)_{s \in S} \in \mathbb{R}_{++}^{|S|}$ (security $s$ pays $1$ unit of account in state $s$ and $0$ otherwise), and then trade spot goods in state $s$ at nonzero prices $\tilde{p}_s \in \mathbb{R}_+^L \setminus \{0\}$. Consumer $i$ chooses $(x_i, \theta_i) \in X_i \times \mathbb{R}^{|S|}$ subject to

$$
\sum_{s \in S} q_s \theta_{i,s} \le 0, \qquad \tilde{p}_s \cdot (x_{i,s} - \omega_{i,s}) \le \theta_{i,s} \quad (s \in S),
$$

with asset clearing $\sum_{i \in I} \theta_{i,s} = 0$ and spot clearing $\sum_{i \in I} x_{i,s} = \sum_{i \in I} \omega_{i,s}$ in every state $s \in S$.

**Theorem (Arrow 1964).**

1. If $(p^*, x^*)$ is an [Arrow–Debreu contingent-claims equilibrium](arrow-debreu-contingent-claims-equilibrium.md) with nonzero state price subvectors $p_s^* \neq 0$ for all $s \in S$, then for every $q \in \mathbb{R}_{++}^{|S|}$, setting $\tilde{p}_s = p_s^* / q_s$ and $\theta_{i,s}^* = \tilde{p}_s \cdot (x_{i,s}^* - \omega_{i,s})$ yields a sequential Arrow-securities equilibrium supporting the same allocation $x^*$.
2. Conversely, if $((q, (\tilde{p}_s)_{s \in S}), (x^*, \theta^*))$ is a sequential Arrow-securities equilibrium, then setting $p_s^* = q_s \tilde{p}_s$ yields an Arrow–Debreu contingent-claims equilibrium $(p^*, x^*)$.

**Proof sketch.** Multiplying each state-$s$ spot budget by $q_s > 0$ and summing with $\sum_s q_s \theta_{i,s} \le 0$ gives the single Arrow–Debreu budget $\sum_s (q_s \tilde{p}_s) \cdot (x_{i,s} - \omega_{i,s}) \le 0$. Conversely, any bundle satisfying the Arrow–Debreu budget can be financed sequentially by setting $\theta_{i,s} = \tilde{p}_s \cdot (x_{i,s} - \omega_{i,s})$, so the two budget sets in $x_i$ coincide; spot clearing gives $\sum_i \theta_{i,s}^* = \tilde{p}_s \cdot \sum_i z_{i,s}^* = 0$ (where $z_{i,s}^* = x_{i,s}^* - \omega_{i,s}$).

## Depends on

- [Date-event contingent-commodity exchange economy](date-event-tree-and-contingent-commodities.md)
- [Arrow–Debreu contingent-claims equilibrium](arrow-debreu-contingent-claims-equilibrium.md)

## Proof depends on

- [Arrow–Debreu contingent-claims equilibrium](arrow-debreu-contingent-claims-equilibrium.md)

## Sources

- Kenneth J. Arrow, "The Role of Securities in the Optimal Allocation of Risk-bearing", *The Review of Economic Studies* 31(2):91–96, 1964, [doi:10.2307/2296188](https://doi.org/10.2307/2296188), Theorems 1–2 (pp. 93–95).
