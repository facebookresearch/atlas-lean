# Large payments are never optimal

In the [screening model](screening-moral-hazard/screening-model.md), take $\Theta$ nonempty and $E$ a nonempty compact metric space. Assume, as in the source's Assumption 1, that $\Theta$ is a topological space carrying a probability measure $\mu$ on its Borel sets, that the maps $(e, \theta) \mapsto c^\theta_e$ and $(e, \theta) \mapsto p^\theta_{e,i}$ are continuous for each $i$, and that output probabilities are bounded away from zero: there is $\underline p > 0$ with $p^\theta_{e,i} \ge \underline p$ for all $\theta \in \Theta$, $e \in E$ and $i$. Let $\Delta x = x_N - x_1$.

**Lemma.** Let $(w, e)$ be a mechanism (incentive compatible, with limited liability) such that $w^{\theta_0}_{i_0} > \Delta x / \underline p^{\,2}$ for some type $\theta_0$ and output $i_0$. Then for every type $\theta$,

$$
u^\theta_{e(\theta)}(w^\theta) \ <\ x_1 \ \le\ u^\theta_{e'}(0) \quad \text{for every } e' \in E ,
$$

so the principal earns strictly more from every type by offering the zero contract to all types, under which each type takes a least-costly effort and incentive compatibility and limited liability hold. Consequently, when the principal maximizes expected profit $\int u^\theta_{e(\theta)}(w^\theta)\, d\mu(\theta)$ over mechanisms whose profit $\theta \mapsto u^\theta_{e(\theta)}(w^\theta)$ is integrable, and there is a map $\theta \mapsto e_0(\theta)$ choosing a least-costly effort for each type such that $\theta \mapsto p^\theta_{e_0(\theta),i}$ is measurable for each $i$ (so that the zero contract with these efforts is such a mechanism, its profit $\sum_i p^\theta_{e_0(\theta),i} x_i$ being bounded and measurable), $(w, e)$ is not optimal, and every optimal mechanism pays at most $\Delta x / \underline p^{\,2}$ on every output, so it is bounded.

*Why.* Fix $\theta$ and write $e = e(\theta)$. Incentive compatibility against the contract $w^{\theta_0}$ at the same effort gives

$$
\sum_i p^\theta_{e,i} w^\theta_i \ge \sum_i p^\theta_{e,i} w^{\theta_0}_i \ge \underline p\, w^{\theta_0}_{i_0} > \Delta x / \underline p,
$$

using $w^{\theta_0} \ge 0$. Hence $\max_i w^\theta_i > \Delta x / \underline p$, and since the payments are nonnegative and each probability is at least $\underline p$,

$$
u^\theta_e(w^\theta) = \sum_i p^\theta_{e,i}(x_i - w^\theta_i) \ \le\ x_N - \underline p \max_i w^\theta_i \ <\ x_N - \Delta x = x_1 .
$$

Under the zero contract the principal gets $\sum_i p^\theta_{e',i} x_i \ge x_1$ whatever effort $e'$ is taken.

## Depends on

- [The screening model](screening-moral-hazard/screening-model.md)
- [Mechanisms with limited liability](screening-moral-hazard/mechanisms-with-limited-liability.md)
- [The principal's payoff](screening-moral-hazard/principal-payoff.md)
- [Bounded mechanisms](screening-moral-hazard/bounded-mechanisms.md)

## Proof depends on

None: the argument above uses only the model and its own computations.

## Sources

- D. Gottlieb and H. Moreira, "Simple contracts with adverse selection and moral hazard", *Theoretical Economics* 17(3) (2022), 1357–1401, <https://doi.org/10.3982/te2992>: Assumption 1 (measurable type space, continuity in $(e, \theta)$, the bound $\underline p$) and Lemma 1 with its proof in Appendix A (Steps 1 and 2). The argument uses a least-costly effort, $e_0 \in \arg\min_e c^\theta_e$. The measurability of the least-costly choice is an added hypothesis; the source obtains feasibility of the zero contract from its Assumption 1. Read in the published version (open access, CC BY-NC 4.0).
