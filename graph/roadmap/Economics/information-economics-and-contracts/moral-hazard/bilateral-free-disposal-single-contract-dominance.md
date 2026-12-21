# Under bilateral free disposal a single contract dominates a menu whose working types have a least element

In the [screening model](screening-moral-hazard/screening-model.md), take the discrete effort space $E=\{0,1\}$, let $\Theta$ be a nonempty compact topological space, and let $\succeq$ be a continuous weak order on $\Theta$ (complete and transitive, with closed upper and lower contour sets), as in the source's Proposition 3. Write $\Delta p^\theta = p^\theta_1 - p^\theta_0$ and $\Delta c^\theta = c^\theta_1 - c^\theta_0$, and call a vector $g \in \mathbb{R}^N$ *nondecreasing* if $g_1 \le \dots \le g_N$. Assume:

1. *incremental distributions are ordered*: if $\theta_H \succeq \theta_L$ then $\sum_i \Delta p^{\theta_H}_i g_i \ge \sum_i \Delta p^{\theta_L}_i g_i$ for every nondecreasing $g$;
2. *incremental costs are nonincreasing in type*: if $\theta_H \succeq \theta_L$ then $\Delta c^{\theta_H} \le \Delta c^{\theta_L}$;
3. *high effort raises output stochastically for every type*: $\sum_i \Delta p^\theta_i g_i \ge 0$ for every nondecreasing $g$ and every $\theta$.

A contract $w$ satisfies *bilateral free disposal* if $0 \le w_{i+1} - w_i \le x_{i+1} - x_i$ for $i = 1, \dots, N - 1$: both the agent's payment and the principal's net output $x - w$ are nondecreasing.

**Theorem.** Let $(w, e)$ be a mechanism every contract of which satisfies bilateral free disposal, and let $\Theta_1 = \{\theta : e(\theta) = 1\}$. Suppose $\Theta_1$ is empty or contains a type $\theta^*$ with $\theta \succeq \theta^*$ for all $\theta \in \Theta_1$. Then there is a contract $\bar w$ satisfying limited liability and bilateral free disposal such that, when every type is offered $\bar w$ and type $\theta$ takes the effort $\bar e(\theta) = 1$ if $\sum_i \Delta p^\theta_i \bar w_i \ge \Delta c^\theta$ and $\bar e(\theta) = 0$ otherwise (an optimal effort under $\bar w$),

$$
u^\theta_{\bar e(\theta)}(\bar w) \ \ge\ u^\theta_{e(\theta)}(w^\theta) \quad \text{for every } \theta \in \Theta .
$$

*Why.* If $\Theta_1$ is empty, let $w^* = 0$; otherwise let $w^* = w^{\theta^*}$. In the second case, incentive compatibility of type $\theta^*$ against effort $0$ gives $a := \sum_i \Delta p^{\theta^*}_i w^*_i \ge \Delta c^{\theta^*}$, and $a \ge 0$ by assumption 3 because $w^*$ is nondecreasing. Put $\bar w = \alpha w^*$, where $\alpha = 0$ if $\Theta_1$ is empty or $\Delta c^{\theta^*} \le 0$, and $\alpha = \Delta c^{\theta^*} / a \in (0, 1]$ otherwise. Scaling by $\alpha \in [0,1]$ preserves limited liability and bilateral free disposal, $0 \le \bar w \le w^*$, and when $\Theta_1$ is nonempty $\sum_i \Delta p^{\theta^*}_i \bar w_i \ge \Delta c^{\theta^*}$.

- *No working type stops working.* For $\theta \in \Theta_1$, $\theta \succeq \theta^*$, so assumptions 1 and 2 give

    $$
    \sum_i \Delta p^\theta_i \bar w_i \ge \sum_i \Delta p^{\theta^*}_i \bar w_i \ge \Delta c^{\theta^*} \ge \Delta c^\theta,
    $$

    hence $\bar e(\theta) = 1$.

- *Each type pays no more at its old effort.* Incentive compatibility of type $\theta$ against the contract $w^*$ (offered to $\theta^*$, or the zero comparison when $\Theta_1$ is empty, using $w^\theta \ge 0$) at the same effort gives

    $$
    \sum_i p^\theta_{e(\theta),i}\, w^\theta_i \ge \sum_i p^\theta_{e(\theta),i}\, w^*_i \ge \sum_i p^\theta_{e(\theta),i}\, \bar w_i,
    $$

    so $u^\theta_{e(\theta)}(\bar w) \ge u^\theta_{e(\theta)}(w^\theta)$.

- *A rise in effort does not hurt the principal.* For a type with $e(\theta) = 0$ and $\bar e(\theta) = 1$,

    $$
    u^\theta_1(\bar w) - u^\theta_0(\bar w) = \sum_i \Delta p^\theta_i (x_i - \bar w_i) \ge 0
    $$

    by assumption 3, since $x - \bar w$ is nondecreasing.

Combining the three points gives the inequality for every type.

## Depends on

- [The screening model](screening-moral-hazard/screening-model.md)
- [Mechanisms with limited liability](screening-moral-hazard/mechanisms-with-limited-liability.md)
- [The principal's payoff](screening-moral-hazard/principal-payoff.md)
- [Mechanisms that offer a single contract](screening-moral-hazard/single-contract-mechanisms.md)

## Proof depends on

None: the argument above uses only the model and its own computations.

## Sources

- D. Gottlieb and H. Moreira, "Simple contracts with adverse selection and moral hazard", *Theoretical Economics* 17(3) (2022), 1357–1401, <https://doi.org/10.3982/te2992>: Section 3, "Bilateral free disposal" (the ordering of incremental distributions, nonincreasing incremental costs, bilateral free disposal), Proposition 3 and its proof in Appendix A, case (i) with $\theta^* \in \Theta_1$, steps (a)–(c). Assumption 2 follows the source's displayed condition,

    $$
    \theta_H \succeq \theta_L \Rightarrow \Delta c^{\theta_H} \le \Delta c^{\theta_L}.
    $$

    Assumption 3, that high effort first-order stochastically dominates low effort for every type, is stated here explicitly; the argument uses it to compare the principal's profit for types whose effort rises, and to sign $a$. This page states the type-by-type dominance for a mechanism whose working types have a least element. Read in the published version (open access, CC BY-NC 4.0).
