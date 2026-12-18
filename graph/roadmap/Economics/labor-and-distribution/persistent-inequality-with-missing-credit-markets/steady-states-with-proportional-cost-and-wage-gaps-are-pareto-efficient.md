
# Steady states with proportional cost and wage gaps are Pareto efficient

In the [economy with self-financed training](steady-state-of-an-economy-with-self-financed-training.md), call an allocation *feasible* from the initial distribution $\lambda$ if it consists of individual consumptions $c'_t(i) \ge 0$ and population distributions $\lambda'_t$, with $\lambda'_0 = \lambda$, $c'_t = \int c'_t(i)\, di$, and $(\lambda'_t, c'_t, \lambda'_{t+1}) \in T$ at every date. A steady state $(\lambda, c, w, x)$ is *Pareto efficient* if no feasible allocation gives every individual at every date $t$ a tail utility $\sum_{s \ge t} \delta^{s - t} u(c'_s(i))$ at least as high as in the steady state, with strict inequality for a set of individuals of positive measure at some date.

If a steady state satisfies

$$x(h) - x(h') = a\, \bigl(w(h) - w(h')\bigr) \qquad \text{for all } h, h' \in H$$

for some constant $a \ge \delta$, then it is Pareto efficient.

## Depends on

- [Steady state of an economy where parents finance their children's training](steady-state-of-an-economy-with-self-financed-training.md)
- [A utility-improving consumption stream costs more](a-utility-improving-consumption-stream-costs-more.md)

## Proof depends on

- [A utility-improving consumption stream costs more](a-utility-improving-consumption-stream-costs-more.md): a proof prerequisite.

The proof is not yet broken down into graph pages; see Expansion.

## Expansion

The proof is not yet broken down into graph pages; it needs:

- the present-value comparison of [the consumption lemma](a-utility-improving-consumption-stream-costs-more.md) is aggregated over individuals for a Pareto-improving allocation, with strict inequality at some date; this needs the steady-state consumptions to be positive and the allocations bounded (proof obligation);
- profit maximization at the steady-state prices is applied at each date, the discounted sums are combined with the proportionality condition, and the source's weighted sum over dates is shown to lead to a contradiction, including the step $a < 1$ in a steady state (proof obligation).

## Sources
- D. Mookherjee and D. Ray, "Persistent inequality", *Review of Economic Studies* 70(2):369–393, 2003, <https://doi.org/10.1111/1467-937X.00248> (version read: the typeset journal article): Section 4, the definition of Pareto efficiency, Proposition 6 with (18), and its proof in the Appendix, (A.12)–(A.16).
