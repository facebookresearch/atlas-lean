# An optimal single contract pays only at an extreme likelihood ratio

In the [screening model](screening-moral-hazard/screening-model.md), take $\Theta$ nonempty and $E$ a nonempty compact metric space. Assume multiplicative separability and, as in the source's Assumption 1, that $\Theta$ is a topological space carrying a probability measure $\mu$ on its Borel sets, that the maps $(e, \theta) \mapsto c^\theta_e$ and $(e, \theta) \mapsto p^\theta_{e,i}$ are continuous for each $i$, and that output probabilities are bounded away from zero: there is $\underline p > 0$ with $p^\theta_{e,i} \ge \underline p$ for all $\theta \in \Theta$, $e \in E$ and $i$. As in the source, an optimal mechanism maximizes the principal's expected profit $\int_\Theta u^\theta_{e(\theta)}(w^\theta)\, d\mu(\theta)$ among all mechanisms (incentive compatible, individually rational, with limited liability).

Let $w^* \in \mathbb{R}^N$ be a contract and $e : \Theta \to E$ efforts such that offering $w^*$ to every type, with type $\theta$ taking $e(\theta)$, is a mechanism (each $e(\theta)$ maximizes $v^\theta_{\cdot}(w^*)$, and $w^* \ge 0$) that maximizes the principal's expected profit among all mechanisms, and such that $\theta \mapsto p^\theta_{e(\theta),i}$ is measurable for each $i$. Write $\bar p_i = \int_\Theta p^\theta_{e(\theta),i}\, d\mu(\theta)$ for the induced probability of output $x_i$, and $h_i = h(x_i)$ for the function in multiplicative separability.

**Theorem.** Either $w^*_i = 0$ for every $i \notin \arg\max_j h_j / \bar p_j$, or $w^*_i = 0$ for every $i \notin \arg\min_j h_j / \bar p_j$.

Positive payments can occur only at maximizers of $h_i/\bar p_i$, or only at minimizers. Payment at more than one output requires a tie at the relevant extreme. In the generic no-tie case discussed by Gottlieb and Moreira (p. 1367), a nonzero optimal contract therefore pays a bonus at just one output.

*Why.* By multiplicative separability, type $\theta$'s gain from switching efforts under a contract $w$ depends on $w$ only through $K(w) = \sum_i h_i w_i$. So every $w \ge 0$ with $K(w) = K(w^*)$ leaves each $e(\theta)$ optimal, and offering it to all types is again a mechanism, with expected profit $\sum_i \bar p_i x_i - \sum_i \bar p_i w_i$. Optimality of $w^*$ therefore makes it minimize $\sum_i \bar p_i w_i$ over $\{w \ge 0 : \sum_i h_i w_i = K\}$, where $K = K(w^*)$. Each $\bar p_i \ge \underline p > 0$.

- If $K = 0$, the zero contract costs $0$ and every nonzero $w \ge 0$ costs more, so $w^* = 0$ and both alternatives hold.
- If $K > 0$, some $h_j > 0$, so $r = \max_j h_j / \bar p_j > 0$ and $\bar p_i \ge h_i / r$ for all $i$. For feasible $w$, $\sum_i \bar p_i w_i \ge \sum_i (h_i / r) w_i = K / r$, with equality exactly when $w_i = 0$ wherever $\bar p_i > h_i / r$, that is, wherever $i \notin \arg\max_j h_j / \bar p_j$. The bound is attained by paying $K / h_j$ at one $j$ in that set. So the minimizer $w^*$ vanishes outside $\arg\max_j h_j / \bar p_j$.
- If $K < 0$, some $h_j < 0$, so $s = \min_j h_j / \bar p_j < 0$ and $\bar p_i \ge h_i / s$ for all $i$. The same argument gives $\sum_i \bar p_i w_i \ge K / s$, with equality exactly when $w$ vanishes outside $\arg\min_j h_j / \bar p_j$, and the bound is attained.

## Depends on

- [The screening model](screening-moral-hazard/screening-model.md)
- [Mechanisms with limited liability](screening-moral-hazard/mechanisms-with-limited-liability.md)
- [The agent's payoff](screening-moral-hazard/agent-payoff.md)
- [The principal's payoff](screening-moral-hazard/principal-payoff.md)
- [Mechanisms that offer a single contract](screening-moral-hazard/single-contract-mechanisms.md)
- [Multiplicative separability](screening-moral-hazard/multiplicative-separability.md)
- [Participation under limited liability](screening-moral-hazard/participation-under-limited-liability.md)

## Proof depends on

- [The agent's payoff change from switching efforts](screening-moral-hazard/agent-payoff-effort-switch.md), for the dependence of the effort gain on $K(w)$.

## Sources

- D. Gottlieb and H. Moreira, "Simple contracts with adverse selection and moral hazard", *Theoretical Economics* 17(3) (2022), 1357–1401, <https://doi.org/10.3982/te2992>: Assumption 1, the definition of an optimal mechanism (expected profit (1) among mechanisms satisfying IC, IR and LL), Proposition 1 and its proof in Appendix A (the restricted program with constraint (22) and conditions (23)). This page states Proposition 1 for the efforts of an optimal single-contract mechanism and proves it by a direct comparison. Read in the published version (open access, CC BY-NC 4.0).
