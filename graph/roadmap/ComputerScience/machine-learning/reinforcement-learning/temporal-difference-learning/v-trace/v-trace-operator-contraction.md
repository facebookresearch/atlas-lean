# The V-trace operator is a contraction whose fixed point is the value of the evaluated policy

Let $M$, $\pi$, $\mu$, $\bar\rho \ge \bar c \ge 0$ and the [V-trace operator](v-trace-operator.md) $\mathcal{R}$, with its weight $\rho_0$, be as there, with $0 < \gamma < 1$. Assume that there exists $\beta \in (0, 1]$ such that $\mathbb{E}_\mu[\rho_0 \mid x_0 = x] \ge \beta$ for every state $x$, and that the [policy $\pi_{\bar\rho}$](policy-evaluated-by-v-trace.md) is given at every state, that is, $\sum_{b \in A} \min\bigl(\bar\rho\mu(b \mid y), \pi(b \mid y)\bigr) > 0$ for every state $y$. Then $\mathcal{R}$ has a unique fixed point $V^{\pi_{\bar\rho}}$, which is the [value function](../../stochastic-policies-and-discounted-occupancy/stoch-value.md) of $\pi_{\bar\rho}$. Furthermore, $\mathcal{R}$ is a contraction mapping in sup-norm with modulus at most $1 - (1 - \gamma)\beta < 1$: for all $V_1, V_2 : X \to \mathbb{R}$,

$$\max_{x \in X} \bigl|\mathcal{R}V_1(x) - \mathcal{R}V_2(x)\bigr| \le \bigl(1 - (1 - \gamma)\beta\bigr) \max_{x \in X} \bigl|V_1(x) - V_2(x)\bigr|.$$

More precisely, $\mathcal{R}$ is an $\eta$-contraction: for every state $x$ and all $V_1, V_2 : X \to \mathbb{R}$, $\bigl|\mathcal{R}V_1(x) - \mathcal{R}V_2(x)\bigr| \le \eta(x) \max_{y \in X} \bigl|V_1(y) - V_2(y)\bigr|$, where, with $c_{-1} = \rho_{-1} = 1$ and $\prod_{i=0}^{t-2} c_i = 1$ for $t = 0$ and $t = 1$,

$$\eta(x) = \gamma^{-1} - (\gamma^{-1} - 1)\,\mathbb{E}_\mu\Bigl[\sum_{t \ge 0} \gamma^t \Bigl(\prod_{i=0}^{t-2} c_i\Bigr) \rho_{t-1} \Bigm| x_0 = x\Bigr] \le 1 - (1 - \gamma)\beta < 1.$$

## Remarks

*The source.* Espeholt and coauthors state: "Theorem 1. Let $\rho_t = \min\bigl(\bar\rho, \frac{\pi(a_t|x_t)}{\mu(a_t|x_t)}\bigr)$ and $c_t = \min\bigl(\bar c, \frac{\pi(a_t|x_t)}{\mu(a_t|x_t)}\bigr)$ be truncated importance sampling weights, with $\bar\rho \ge \bar c$. Assume that there exists $\beta \in (0, 1]$ such that $\mathbb{E}_\mu \rho_0 \ge \beta$. Then the operator $\mathcal{R}$ defined by (1) has a unique fixed point $V^{\pi_{\bar\rho}}$, which is the value function of the policy $\pi_{\bar\rho}$ defined by $\pi_{\bar\rho}(a|x) \overset{\mathrm{def}}{=} \frac{\min(\bar\rho\mu(a|x), \pi(a|x))}{\sum_{b \in A} \min(\bar\rho\mu(b|x), \pi(b|x))}$, (2) Furthermore, $\mathcal{R}$ is a $\eta$-contraction mapping in sup-norm, with $\eta \overset{\mathrm{def}}{=} \gamma^{-1} - (\gamma^{-1} - 1)\mathbb{E}_\mu\bigl[\sum_{t \ge 0} \gamma^t \bigl(\prod_{i=0}^{t-2} c_i\bigr) \rho_{t-1}\bigr] \le 1 - (1 - \gamma)\beta < 1$." (supplementary material, Appendix A.1). Its proof uses "the notation that $c_{-1} = \rho_{-1} = 1$ and $\prod_{s=0}^{t-2} c_s = 1$ for $t = 0$ and $1$". The expectations in $\mathbb{E}_\mu \rho_0$ and in $\eta$ are those of the operator, at $x_0 = x$; the proof bounds $|\mathcal{R}V_1(x) - \mathcal{R}V_2(x)|$ by $\eta \|V_1 - V_2\|_\infty$. The statement takes $\gamma > 0$, as $\eta$ involves $\gamma^{-1}$, nonnegative truncation levels, and $\pi_{\bar\rho}$ given at every state, as the theorem's conclusion uses it there.

*The truncation levels.* The source's Remark 1 there says that "$\bar\rho$ impacts the fixed-point of the operator, thus the policy $\pi_{\bar\rho}$ which is evaluated", while "$\bar c$ impacts the contraction modulus $\eta$ of $\mathcal{R}$".

## Depends on

- [Markov decision process](../../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [History-dependent randomized policies and trajectory laws](../../../../heuristic-search-and-planning/markov-decision-processes/history-dependent-policies/history-dependent-randomized-policies-and-trajectory-laws.md)
- [V-trace operator](v-trace-operator.md)
- [Policy evaluated by V-trace](policy-evaluated-by-v-trace.md)
- [Value of a stochastic policy](../../stochastic-policies-and-discounted-occupancy/stoch-value.md)

## Proof depends on

- [V-trace operator](v-trace-operator.md)
- [Policy evaluated by V-trace](policy-evaluated-by-v-trace.md)
- [Value of a stochastic policy](../../stochastic-policies-and-discounted-occupancy/stoch-value.md)
- [Bellman consistency for stochastic policies](../../stochastic-policies-and-discounted-occupancy/stoch-value-eq.md)

## Sources

- L. Espeholt, H. Soyer, R. Munos, K. Simonyan, V. Mnih, T. Ward, Y. Doron, V. Firoiu, T. Harley, I. Dunning, S. Legg, K. Kavukcuoglu, *IMPALA: Scalable Distributed Deep-RL with Importance Weighted Actor-Learner Architectures*, Proceedings of the 35th International Conference on Machine Learning (ICML 2018), PMLR 80, pp. 1407–1416, and its supplementary material; also arXiv:1802.01561v3.
