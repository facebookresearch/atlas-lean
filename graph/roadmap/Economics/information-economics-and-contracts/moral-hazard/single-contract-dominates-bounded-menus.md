# A single contract dominates any bounded menu under multiplicative separability

In the [screening model](screening-moral-hazard/screening-model.md), take $\Theta$ nonempty and $E$ a nonempty compact metric space. Assume multiplicative separability and, as in the source's Assumption 1, that $\Theta$ is a topological space carrying a probability measure $\mu$ on its Borel sets, that the maps $(e, \theta) \mapsto c^\theta_e$ and $(e, \theta) \mapsto p^\theta_{e,i}$ are continuous, and that $p^\theta_{e,i} \ge \underline p$ for all $\theta$, $e$ and $i$, for some $\underline p > 0$.

**Theorem.** Let $(w, e)$ be a bounded optimal mechanism, one that maximizes the principal's expected payoff $\int_\Theta u^\theta_{e(\theta)}(w^\theta)\, \mu(d\theta)$ among all mechanisms. Then there is a contract $\bar w \in \mathbb{R}^N$ with $\bar w_i \ge 0$ for all $i$ such that for every type $\theta$ some effort $\bar e(\theta)$ maximizing $v^\theta_{\cdot}(\bar w)$ over $E$ satisfies

$$
u^\theta_{\bar e(\theta)}(\bar w) \ \ge\ u^\theta_{e(\theta)}(w^\theta) .
$$

Offering the one contract $\bar w$ to every type, each type taking such an effort, is again a mechanism (incentive compatible with limited liability), and it gives the principal at least as much from every type as $(w, e)$ does.

## Depends on

- [The screening model](screening-moral-hazard/screening-model.md)
- [Mechanisms with limited liability](screening-moral-hazard/mechanisms-with-limited-liability.md)
- [The agent's payoff](screening-moral-hazard/agent-payoff.md)
- [The principal's payoff](screening-moral-hazard/principal-payoff.md)
- [Mechanisms that offer a single contract](screening-moral-hazard/single-contract-mechanisms.md)
- [Bounded mechanisms](screening-moral-hazard/bounded-mechanisms.md)
- [Multiplicative separability](screening-moral-hazard/multiplicative-separability.md)

## Proof depends on

- [The agent's payoff change from switching efforts](screening-moral-hazard/agent-payoff-effort-switch.md)
- [The principal's payoff change from switching efforts](screening-moral-hazard/principal-payoff-effort-switch.md)
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../Topology/metric-spaces/heine-borel.md), for the compactness of $\bar M \subseteq \mathbb{R}^N$ and for the closed and bounded images in $\mathbb{R}$.
- [The continuous image of a compact space is compact](../../../Topology/compactness/compact-image.md), for the images of $\bar M$ under $H$ and of $E$ under type $\theta$'s payoff.

## Sources

- D. Gottlieb and H. Moreira, "Simple contracts with adverse selection and moral hazard", *Theoretical Economics* 17(3) (2022), 1357–1401, <https://doi.org/10.3982/te2992>: the proof of Theorem 1 in Appendix A (Cases 1–3, inequalities (9)–(20)). The source applies this argument to an optimal mechanism, which is bounded by its Lemma 1. Read in the published version (open access, CC BY-NC 4.0).
