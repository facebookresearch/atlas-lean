# Milgrom–Stokey No-Trade Theorem

When traders share a common prior and start from an ex ante efficient allocation, the arrival of private information cannot create gains from speculative trade: if it is common knowledge that a trade is acceptable to everyone, then nobody strictly gains from it, and with strictly concave utilities the trade is null on the common-knowledge event.

## Statement

Let an [information economy](rational-expectations-information-economy.md) with finite state space $\Omega$, full-support common prior $\pi$, information partitions $\mathcal{P}_i$ and meet $\mathcal{M}$ be given, and suppose the endowment allocation $e$ is ex ante Pareto optimal. Let $t$ be a trade and $\omega_0 \in \Omega$ a state at which the event

$$
A = \{\omega \in \Omega : t \text{ is acceptable to every agent } i \text{ at } \omega\}
$$

is [common knowledge](../../../GameTheory/noncooperative-games/common-knowledge-and-the-agreement-theorem/is-common-knowledge-at.md), that is $\mathcal{M}(\omega_0) \subseteq A$. Then:

1. every agent is indifferent between trading and not trading given that agent's information: $U_i\bigl(e_i + t_i \mid \mathcal{P}_i(\omega)\bigr) = U_i\bigl(e_i \mid \mathcal{P}_i(\omega)\bigr)$ for every $i$ and every $\omega \in \mathcal{M}(\omega_0)$;
2. if moreover every $v_i(\cdot, \omega)$ is strictly concave, then $t_i(\omega) = 0$ for every $i$ and every $\omega \in \mathcal{M}(\omega_0)$.

Milgrom and Stokey assume only concordant beliefs; the common-prior version stated here is a special case.

**Proof sketch.** Let $E = \mathcal{M}(\omega_0)$. Since $E$ is a cell of the meet, it is a union of cells of each $\mathcal{P}_i$, and $t$ is acceptable to agent $i$ on each of these cells because $E \subseteq A$. Weighting the interim inequalities by the probabilities of the cells and adding gives

$$
\sum_{\omega \in E} \pi(\omega)\, v_i\bigl(e_i(\omega) + t_i(\omega), \omega\bigr) \ge \sum_{\omega \in E} \pi(\omega)\, v_i\bigl(e_i(\omega), \omega\bigr) \quad \text{for every } i.
$$

Define the trade $t'$ by $t' = t$ on $E$ and $t' = 0$ off $E$; then $e + t'$ is feasible and $U_i(e_i + t'_i) \ge U_i(e_i)$ for every $i$. Ex ante Pareto optimality of $e$ rules out a strict inequality for any agent, so the displayed inequalities are equalities; since each is a sum of cellwise inequalities with positive weights, every cellwise inequality is an equality, which is part 1. For part 2, the allocation $e + \frac{1}{2} t'$ is feasible, and concavity gives $U_i(e_i + \frac{1}{2} t'_i) \ge \frac{1}{2} U_i(e_i + t'_i) + \frac{1}{2} U_i(e_i) = U_i(e_i)$ for every $i$, strictly for any agent with $t'_i \ne 0$ because $\pi$ has full support and $v_i(\cdot, \omega)$ is strictly concave. Pareto optimality of $e$ therefore forces $t'_i = 0$ for every $i$, that is $t = 0$ on $E$.

## Depends on

- [Rational Expectations Information Economy](rational-expectations-information-economy.md)
- [Common Knowledge at a State](../../../GameTheory/noncooperative-games/common-knowledge-and-the-agreement-theorem/is-common-knowledge-at.md)

## Proof depends on

- [Rational Expectations Information Economy](rational-expectations-information-economy.md)
- [Common Knowledge at a State](../../../GameTheory/noncooperative-games/common-knowledge-and-the-agreement-theorem/is-common-knowledge-at.md)

## Sources

- Paul Milgrom and Nancy Stokey, "Information, trade and common knowledge", *Journal of Economic Theory* 26(1):17–27, 1982, [doi:10.1016/0022-0531(82)90046-1](https://doi.org/10.1016/0022-0531(82)90046-1).
