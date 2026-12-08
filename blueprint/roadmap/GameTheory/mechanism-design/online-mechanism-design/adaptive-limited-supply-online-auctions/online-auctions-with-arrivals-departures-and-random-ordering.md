# Online auctions with arrivals, departures and random ordering

A seller has $k$ identical goods and knows only the number $n$ of agents and the horizon $[0, T]$. Agent $i$ has a private type $\theta_i = (v_i, a_i, d_i)$: a value $v_i > 0$ for one item, an arrival time $a_i \in [0, T]$ and a departure time $d_i \in [a_i, T]$, with no value for an item outside $[a_i, d_i]$ and quasilinear utility. Under the *random ordering hypothesis* an adversary chooses a set of values $\{v_1, \dots, v_n\}$ and a set of arrival-departure intervals, and the values are matched to the intervals by a uniformly random permutation.

As a direct mechanism, agent $i$ may report any $\hat\theta_i = (\hat v_i, \hat a_i, \hat d_i)$ with $a_i \le \hat a_i \le \hat d_i$ (no early arrival). Allocations $q_i(t, \hat\theta) \in \{0, 1\}$ are non-decreasing in $t$, allocations and payments $p_i(\hat\theta)$ are decided by the reported departure using only information available so far, losers pay $0$ and winners pay between $0$ and $\hat v_i$. A mechanism is *strategyproof* if truthful reporting maximizes each agent's (expected) utility against every profile of other types and every report with $a_i \le \hat a_i \le \hat d_i$. A mechanism is *$c$-competitive* for efficiency (revenue) if its expected efficiency (revenue), over its randomness and the random matching, is at least $1/c$ times the offline benchmark; for $k = 1$ the benchmarks are the highest value $v^{(1)}$ for efficiency and the second-highest value $v^{(2)}$ for revenue.

## Depends on

None.

## Proof depends on

None.

## Sources

- Mohammad T. Hajiaghayi, Robert Kleinberg and David C. Parkes, "Adaptive Limited-Supply Online Auctions", Proceedings of the 5th ACM Conference on Electronic Commerce (EC 2004), 71–80, doi:10.1145/988772.988784, Section 2, Definition 1 and the benchmarks (pp. 72–73).
