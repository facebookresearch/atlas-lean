# Flow-induced virtual values

In [an independent multi-item auction](independent-multi-item-auctions-and-simple-benchmarks.md), add a null type $\varnothing$ with $\pi_i(\varnothing) = 0$ and $p_i(\varnothing) = 0$. Taking nonnegative multipliers $\lambda_i(t_i, t_i')$ on the incentive constraints $t_i \cdot \pi_i(t_i) - p_i(t_i) \ge t_i \cdot \pi_i(t_i') - p_i(t_i')$, for $t_i' \in T_i \cup \{\varnothing\}$, the maximum of the partial Lagrangian over feasible $\pi$ and arbitrary $p$ is finite if and only if, for every buyer $i$, $\lambda_i$ is a flow from a source sending $f_i(t_i)$ into each type $t_i$, along edges $t_i \to t_i'$ of weight $\lambda_i(t_i, t_i')$, to the sink $\varnothing$. For such a flow, the *virtual value function* is

$$
\Phi_i(t_i) = t_i - \frac{1}{f_i(t_i)} \sum_{t_i' \in T_i} \lambda_i(t_i', t_i)\,(t_i' - t_i).
$$

## Proof sketch

Each payment $p_i(t_i)$ is unconstrained in the Lagrangian, with coefficient

$$
f_i(t_i) + \sum_{t'} \lambda_i(t', t_i) - \sum_{t'} \lambda_i(t_i, t'),
$$

which must vanish for the maximum to be finite: this is flow conservation at $t_i$. Conversely, when it vanishes the Lagrangian depends only on the bounded allocation.

## Depends on

- [Independent multi-item auctions and simple benchmarks](independent-multi-item-auctions-and-simple-benchmarks.md)

## Proof depends on

None.

## Sources

- Yang Cai, Nikhil R. Devanur and S. Matthew Weinberg, "A Duality Based Unified Approach to Bayesian Mechanism Design", Proceedings of the 48th Annual ACM Symposium on Theory of Computing (STOC 2016), 926–939, doi:10.1145/2897518.2897645, Section 3, Definitions 1–3 and Lemma 1 (pp. 929–930).
