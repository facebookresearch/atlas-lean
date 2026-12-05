# Recursive form of the step-wise importance-sampling estimate

Let $\pi_1$ and $\pi_0$ be
stationary stochastic policies, let $\gamma \in \mathbb{R}$, and let
$\tau = (s_1, a_1, r_1, \ldots, s_H, a_H, r_H, s_{H+1})$ be a trajectory with per-step importance
ratios $\rho_t = \pi_1(a_t \mid s_t) / \pi_0(a_t \mid s_t)$, where $x / 0 = 0$, cumulative ratios
$\rho_{1:t} = \prod_{t'=1}^{t} \rho_{t'}$ and step-wise importance-sampling estimate
$V_{\mathrm{step\text{-}IS}} = \sum_{t=1}^{H} \gamma^{t-1} \rho_{1:t} \, r_t$. There are real
numbers $V^0, V^1, \ldots$ with $V^0 = 0$ and

$$
V^{H+1-t} = \rho_t \big(r_t + \gamma V^{H-t}\big) \qquad (t = 1, \ldots, H),
$$

and any such numbers satisfy $V^H = V_{\mathrm{step\text{-}IS}}$ and, for $k = 0, \ldots, H$,

$$
V^{H-k} = \sum_{u=k+1}^{H} \gamma^{u-k-1} \Big(\prod_{t'=k+1}^{u} \rho_{t'}\Big) r_u :
$$

unrolling the recursion multiplies the reward at step $t$ by $\gamma^{t-1} \rho_{1:t}$. The
statement indexes steps from $0$: step $t$ is index $t - 1$.

## Sources

- N. Jiang and L. Li, *Doubly Robust Off-policy Value Evaluation for Reinforcement Learning*, ICML 2016, arXiv:1511.03722v3, §4.1, Eq. (9), which defines the numbers $V^{H+1-t}_{\mathrm{step\text{-}IS}}$ by this recursion and states without proof that $V^{H}_{\mathrm{step\text{-}IS}}$ is the step-wise estimate of §3.2.2, Eq. (5). The source does not give the formula for $V^{H-k}$ with $k \ge 1$.
