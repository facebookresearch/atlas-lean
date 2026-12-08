# A common zero of virtual values makes Vickrey with that reserve robustly optimal

In the model of [auctions with unknown resale](auctions-with-unknown-resale-and-the-robust-revenue-problem.md), suppose there is $r \in [0,1]$ such that every bidder's [virtual valuation](../virtual-value.md) $\nu_i(\theta) = \theta - (1 - F_i(\theta))/f_i(\theta)$ is negative for $\theta < r$ and positive for $\theta > r$; no monotonicity of $\nu_i$ is assumed. Then the Vickrey auction with the common reserve price $r$, the [ACV auction](ausubel-cramton-vickrey-auction.md) with all reserves equal to $r$, solves the robust revenue problem $\max_\Gamma \inf_v \mathrm{Rev}(\Gamma, v)$. In particular, with symmetric bidders whose virtual valuations are not monotone, so that Myerson's optimal auction randomizes on ironing intervals, robustness to resale can make efficient allocation optimal.

## Proof sketch

Let $v$ be Bertrand resale, written $v_i(x;\theta) = \sum_j v_{ij}(\theta) x_j$, with derivatives $v'_{ij}$ in $\theta_i$. At a profile without ties, with highest bidder $i^*$, only $v'_{i^*i^*} = 1$ is nonzero among the terms that multiply $x_{i^*}$, and $\sum_i v_{ij} = \theta_{(1)}$ for every $j$, so the virtual surplus of an allocation $x$ is $\sum_j \mu_j(\theta) x_j$ with $\mu_{i^*}(\theta) = \nu_{i^*}(\theta_{i^*})$ and, for $j \neq i^*$, $\mu_j(\theta) = \theta_{(1)}$ $- \frac{1 - F_{i^*}}{f_{i^*}}(\theta_{i^*})\, v'_{i^*j}(\theta)$ $- \frac{1 - F_j}{f_j}(\theta_j)\, v'_{jj}(\theta)$ $\le \mu_{i^*}(\theta)$, as $v'_{i^*j} = 1$ and $v'_{jj} \ge 0$. Hence the virtual surplus of every feasible allocation is at most $\max\{0, \nu_{i^*}(\theta_{i^*})\}$, which is the virtual surplus of selling to the highest bidder exactly when $\theta_{i^*} > r$, the allocation of the Vickrey auction with reserve $r$. By the revelation principle for the fixed procedure $v$ and the revenue formula under Bertrand resale, with type $0$ guaranteed a nonnegative payoff by non-participation, every auction earns at most the expected virtual surplus of that allocation under $v$. The Vickrey auction with reserve $r$ is incentive compatible under $v$, since truthful bidding survives any resale, and its type $0$ never wins and gains nothing in resale, so by the revenue formula its truthful revenue equals that expected virtual surplus. Since truthful bidding survives every resale procedure, it earns at least this under every $v'$, while every auction earns at most this under $v$; this solves the robust problem.

## Depends on

- [Auctions with unknown resale and the robust revenue problem](auctions-with-unknown-resale-and-the-robust-revenue-problem.md)
- [Ausubel–Cramton–Vickrey auction](ausubel-cramton-vickrey-auction.md)
- [Virtual valuation](../virtual-value.md)

## Proof depends on

- [Expected revenue under Bertrand resale is expected virtual surplus](expected-revenue-under-bertrand-resale-is-expected-virtual-surplus.md)
- [Truthful bidding in an Ausubel–Cramton–Vickrey auction survives any resale](truthful-bidding-in-an-ausubel-cramton-vickrey-auction-survives-any-resale.md)

## Sources

- Gabriel Carroll and Ilya Segal, "Robustly Optimal Auctions with Unknown Resale Opportunities", Review of Economic Studies 86(4) (2019), 1527–1555, doi:10.1093/restud/rdy041 (advance article 2018), Section 5.3, Proposition 4 and the discussion after it (p. 20).
