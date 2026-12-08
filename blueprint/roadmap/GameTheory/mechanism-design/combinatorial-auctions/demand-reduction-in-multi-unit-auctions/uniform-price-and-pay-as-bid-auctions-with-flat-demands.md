# Uniform-price and pay-as-bid auctions with flat demands

One unit of a perfectly divisible good is sold to $I$ bidders. Bidder $i$ observes a type $s_i \in [0, 1]$, types having a joint density positive on $(0, 1)^I$, and has *flat demand*: a constant marginal value $v_i(s) \in [0, 1]$ for quantities up to a capacity $\lambda_i \in (0, 1)$, with $\sum_{j \ne i} \lambda_j \ge 1$ for each $i$, and utility $q_i v_i - P_i$. Assume $v_i$ is strictly increasing in $s_i$, weakly increasing in $s_{-i}$ and continuous (value monotonicity), and that $s_i > s_j$ implies $v_i(s) > v_j(s)$ (types rank values). In a *conventional auction* each bidder submits a weakly decreasing bid function $b_i(\cdot, s_i) : [0, 1] \to [0, \infty)$ that is right-continuous at $q = 0$ and left-continuous on $(0, 1]$, the market-clearing price $\bar p$ is the highest rejected bid, and the good goes to the highest bids; the *uniform-price auction* charges $\bar p$ per unit won and the *pay-as-bid auction* charges the winning bids, $P_i = \int_0^{Q_i} b_i(y, s_i)\, dy$. An assignment $Q^*$ is *ex post efficient* if $Q^*(s)$ maximizes $\sum_i u_i(v_i(s), Q_i(s), 0)$ subject to $\sum_i Q_i(s) \le 1$. For an ex post efficient assignment $Q^*$, let $\tau_i^q(s_{-i})$ be the least type at which bidder $i$ gets at least $q$, let $w_i^q(x, y) = \mathbb E[v_i \mid s_i = x, \tau_i^q = y]$ and $w_i^+(x, x) = \lim_{q \downarrow 0} w_i^q(x, x)$; the *generalized winner's curse* holds if $w_i^q(x, x)$ is weakly decreasing in $q$ for all $i$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Lawrence M. Ausubel, Peter Cramton, Marek Pycia, Marzena Rostek and Marek Weretka, "Demand Reduction and Inefficiency in Multi-Unit Auctions", Review of Economic Studies 81(4) (2014), 1366–1400, doi:10.1093/restud/rdu023, Section 3 and Section 4.1, Assumptions 1–3 and the Definition of $\tau_i^q$ (pp. 1377–1379).
