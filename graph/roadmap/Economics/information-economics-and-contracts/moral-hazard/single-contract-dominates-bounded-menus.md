# A single contract dominates any bounded menu under multiplicative separability

In [screening with moral hazard under limited liability](screening-with-moral-hazard-under-limited-liability.md), assume multiplicative separability and, as in the source's Assumption 1, that $\Theta$ is a topological space carrying a probability measure $\mu$ on its Borel sets, that the maps $(e, \theta) \mapsto c^\theta_e$ and $(e, \theta) \mapsto p^\theta_{e,i}$ are continuous, and that $p^\theta_{e,i} \ge \underline p$ for all $\theta$, $e$ and $i$, for some $\underline p > 0$.

**Theorem.** Let $(w, e)$ be a bounded optimal mechanism, one that maximizes the principal's expected payoff $\int_\Theta u^\theta_{e(\theta)}(w^\theta)\, \mu(d\theta)$ among all mechanisms. Then there is a contract $\bar w \in \mathbb{R}^N$ with $\bar w_i \ge 0$ for all $i$ such that for every type $\theta$ some effort $\bar e(\theta)$ maximizing $v^\theta_{\cdot}(\bar w)$ over $E$ satisfies

$$
u^\theta_{\bar e(\theta)}(\bar w) \ \ge\ u^\theta_{e(\theta)}(w^\theta) .
$$

Offering the one contract $\bar w$ to every type, each type taking such an effort, is again a mechanism (incentive compatible with limited liability), and it gives the principal at least as much from every type as $(w, e)$ does.

*Why.* Let $M = \{w^\theta : \theta \in \Theta\}$; since $v^\theta_{\hat e}$ is continuous in the contract, incentive compatibility holds against every contract in the closure $\bar M$ too, and $\bar M$ is compact because $M$ is bounded. The effort-switch formulas of the model page drive the argument. There are three cases.

1. If $\sum_i h_i (x_i - w^\theta_i) \ge 0$ for all $\theta$, take $\bar w$ maximizing $H$ over $\bar M$. For a type $\theta$, let $e^+$ maximize its payoff under $\bar w$. Optimality of $e^+$ under $\bar w$ and incentive compatibility of $e(\theta)$ under $w^\theta$ give

    $$
    [I(e(\theta),\theta) - I(e^+,\theta)]\,(H(\bar w) - H(w^\theta)) \ge 0.
    $$

    If $H(\bar w) > H(w^\theta)$, set $\bar e(\theta) = e^+$, so $I(e(\theta),\theta) \ge I(\bar e(\theta),\theta)$. If $H(\bar w) = H(w^\theta)$, the same two inequalities show $e(\theta)$ is itself optimal under $\bar w$; set $\bar e(\theta) = e(\theta)$. Incentive compatibility against $\bar w \in \bar M$ at effort $e(\theta)$ gives $u^\theta_{e(\theta)}(\bar w) \ge u^\theta_{e(\theta)}(w^\theta)$, and since $\sum_i h_i (x_i - \bar w_i) \ge 0$ (a closed condition on $\bar M$), the effort change gives $u^\theta_{\bar e(\theta)}(\bar w) \ge u^\theta_{e(\theta)}(\bar w)$.

2. If $\sum_i h_i (x_i - w^\theta_i) \le 0$ for all $\theta$, the same argument works with $\bar w$ minimizing $H$ over $\bar M$.
3. Otherwise there are $\theta_+, \theta_-$ with

    $$
    \sum_i h_i (x_i - w^{\theta_+}_i) > 0 > \sum_i h_i (x_i - w^{\theta_-}_i).
    $$

    Scaled contracts $\alpha w^{\hat\theta}$, $\alpha \in [0, 1]$, keep incentive compatibility: limited liability makes them no more attractive than $w^{\hat\theta}$. Write $H(x) = \sum_i h_i x_i$. If $H(x) \ge 0$ then $0 \le H(x) < H(w^{\theta_-})$, and $\bar w = (H(x)/H(w^{\theta_-}))\, w^{\theta_-}$; if $H(x) < 0$ then $H(w^{\theta_+}) < H(x) < 0$, and $\bar w = (H(x)/H(w^{\theta_+}))\, w^{\theta_+}$. Either way $\bar w$ is a scaled contract with $\sum_i h_i (x_i - \bar w_i) = 0$. Then any maximizer $\bar e(\theta)$ of type $\theta$'s payoff under $\bar w$ leaves the principal's payoff unchanged relative to $e(\theta)$ (by MS), and incentive compatibility against $\bar w$ gives $u^\theta_{e(\theta)}(\bar w) \ge u^\theta_{e(\theta)}(w^\theta)$.

In every case the maximizers used exist: $H$ is continuous on the nonempty compact $\bar M$, and type $\theta$'s payoff is continuous on the nonempty compact $E$, so each image is a nonempty compact subset of $\mathbb{R}$, which is closed and bounded and therefore contains its maximum and minimum.

## Depends on

- [Screening with moral hazard under limited liability](screening-with-moral-hazard-under-limited-liability.md), for the model, mechanisms and multiplicative separability.

## Proof depends on

- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../Topology/metric-spaces/heine-borel.md), for the compactness of $\bar M \subseteq \mathbb{R}^N$ and for the closed and bounded images in $\mathbb{R}$.
- [The continuous image of a compact space is compact](../../../Topology/compactness/compact-sets-and-compact-spaces/compact-image.md), for the images of $\bar M$ under $H$ and of $E$ under type $\theta$'s payoff.

## Sources

- D. Gottlieb and H. Moreira, "Simple contracts with adverse selection and moral hazard", *Theoretical Economics* 17(3) (2022), 1357–1401, <https://doi.org/10.3982/te2992>: the proof of Theorem 1 in Appendix A (Cases 1–3, inequalities (9)–(20)). The source applies this argument to an optimal mechanism, which is bounded by its Lemma 1. Read in the published version (open access, CC BY-NC 4.0).
