# Revenue is at most virtual welfare for any flow

In [an independent multi-item auction](independent-multi-item-auctions-and-simple-benchmarks.md), let $\lambda$ be any flow as in [flow-induced virtual values](flow-induced-virtual-values.md), with virtual value function $\Phi$, and $M = (\pi, p)$ any Bayesian incentive compatible mechanism. Then

$$
\sum_{i=1}^n \sum_{t_i \in T_i} f_i(t_i)\, p_i(t_i) \le \sum_{i=1}^n \sum_{t_i \in T_i} f_i(t_i)\, \pi_i(t_i) \cdot \Phi_i(t_i).
$$

Moreover, for the optimal dual flow $\lambda^*$, the revenue-optimal mechanism's allocation maximizes virtual welfare with respect to $\Phi^*$ over all feasible reduced forms, and its virtual welfare equals its revenue.

## Proof sketch

For a flow, the Lagrangian equals the virtual welfare of $\pi$. Written instead as revenue plus $\lambda$-weighted incentive slacks, it is at least the revenue of any Bayesian incentive compatible mechanism, since slacks and multipliers are nonnegative. Strong duality gives equality at the optimum.

## Depends on

- [Independent multi-item auctions and simple benchmarks](independent-multi-item-auctions-and-simple-benchmarks.md)
- [Flow-induced virtual values](flow-induced-virtual-values.md)

## Proof depends on

None.

## Sources

- Yang Cai, Nikhil R. Devanur and S. Matthew Weinberg, "A Duality Based Unified Approach to Bayesian Mechanism Design", Proceedings of the 48th Annual ACM Symposium on Theory of Computing (STOC 2016), 926–939, doi:10.1145/2897518.2897645, Section 3, Theorem 2 and its proof (p. 930).
