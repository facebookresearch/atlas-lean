# Allocation with costly verification and no transfers

A principal allocates one indivisible good among agents $i \in \{1, \dots, I\}$ without transfers. Allocating to $i$ is worth $t_i$ to the principal, where $t_i$ is $i$'s private type; the types are independent, $t_i$ has a strictly positive density on $[\underline t_i, \bar t_i]$ with $0 \le \underline t_i < \bar t_i < \infty$, and keeping the good is worth $0$. The principal can check agent $i$'s type at cost $c_i > 0$, which reveals it perfectly, and every agent strictly prefers receiving the good, so an agent's payoff is its probability of receiving it.

It suffices to consider direct mechanisms that check at most one agent and give the good to a checked agent found truthful: a mechanism is a pair $(p, q)$ of functions $p_i, q_i : \prod_j [\underline t_j, \bar t_j] \to [0, 1]$ with $\sum_i p_i(t) \le 1$ and $q_i \le p_i$, where $p_i(t)$ is the probability that $i$ gets the good and $q_i(t)$ the probability that $i$ is checked and gets it. The principal maximizes

$$
\mathbb E_t \sum_i \big( p_i(t)\, t_i - q_i(t)\, c_i \big)
$$

subject to incentive compatibility, for all $i$ and $t_i, t_i'$,

$$
\mathbb E_{t_{-i}}\, p_i(t) \ge \mathbb E_{t_{-i}} \big[ p_i(t_i', t_{-i}) - q_i(t_i', t_{-i}) \big].
$$

Mechanisms with the same reduced forms $\mathbb E_{t_{-i}} p_i$ and $\mathbb E_{t_{-i}} q_i$ up to null sets are *equivalent*.

## Depends on

None.

## Proof depends on

None.

## Sources

- Elchanan Ben-Porath, Eddie Dekel and Barton L. Lipman, "Optimal Allocation with Costly Verification", American Economic Review 104(12) (2014), 3779–3813, doi:10.1257/aer.104.12.3779, Section I (pp. 3782–3784).
- Elchanan Ben-Porath, Eddie Dekel and Barton L. Lipman, "Optimal Allocation with Costly Verification: Online Appendix" (May 2014), Part 1, the reduction to direct mechanisms $(p, q)$.
