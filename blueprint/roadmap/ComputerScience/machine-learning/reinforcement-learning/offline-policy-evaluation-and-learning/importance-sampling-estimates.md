# Importance-sampling estimates of a target policy's value from behavior-policy data

Let $M$
be a Markov decision process with finitely many states $S$ and actions $A$, mean rewards
$R(s, a) \in \mathbb{R}$ and transition probabilities $P(s' \mid s, a)$ that are nonnegative and sum
to $1$ over $s'$, let $\gamma \in \mathbb{R}$, let $\mu$ be a probability mass function on $S$, let
$\pi_1$ (the target policy) and $\pi_0$ (the behavior policy) be stationary stochastic policies, let
$H \in \mathbb{N}$, and let $D = (\tau^{(1)}, \ldots, \tau^{(n)})$ be a dataset of $n \ge 1$
trajectories, each of the form $(s_1, a_1, r_1, \ldots, s_H, a_H, r_H, s_{H+1})$. The target is
the $H$-step value of $\pi_1$ under its trajectory law (see `hStepValue`),
$v^{\pi_1, H} = \mathbb{E}_{(\mu, \pi_1)}[\sum_{t=1}^{H} \gamma^{t-1} R(s_t, a_t)]$. On a
trajectory, the per-step importance ratio is $\rho_t = \pi_1(a_t \mid s_t) / \pi_0(a_t \mid s_t)$
and the cumulative ratio is $\rho_{1:t} = \prod_{t'=1}^{t} \rho_{t'}$; on $\tau^{(i)}$ they are
$\rho^{(i)}_t$ and $\rho^{(i)}_{1:t}$, and $w_t = \frac{1}{n} \sum_{i=1}^{n} \rho^{(i)}_{1:t}$ is
their average. The trajectory-wise, step-wise, weighted trajectory-wise and weighted step-wise
importance-sampling estimates of a trajectory of $D$ are

$$
V_{\mathrm{IS}} = \rho_{1:H} \sum_{t=1}^{H} \gamma^{t-1} r_t, \qquad
V_{\mathrm{step\text{-}IS}} = \sum_{t=1}^{H} \gamma^{t-1} \rho_{1:t} \, r_t,
$$



$$
V_{\mathrm{WIS}} = \frac{\rho_{1:H}}{w_H} \sum_{t=1}^{H} \gamma^{t-1} r_t, \qquad
V_{\mathrm{step\text{-}WIS}} = \sum_{t=1}^{H} \gamma^{t-1} \frac{\rho_{1:t}}{w_t} \, r_t .
$$

The record holds $v^{\pi_1, H}$ and the averages over the $n$ trajectories of $D$ of these four
estimates. Divisions use the convention $x / 0 = 0$: a ratio is $0$ where
$\pi_0(a_t \mid s_t) = 0$, and a weighted term is $0$ where the average $w_t$ it divides by is $0$.

## Sources

- N. Jiang and L. Li, *Doubly Robust Off-policy Value Evaluation for Reinforcement Learning*, ICML 2016, arXiv:1511.03722v3, §3.1–3.2 (setting) and §3.2.2, Eqs. (4)–(7), with the average over the dataset; D. Precup, R. S. Sutton and S. Singh, *Eligibility Traces for Off-Policy Policy Evaluation*, ICML 2000, §3, Eqs. (2)–(3), and §4, which give the importance-sampling, weighted and per-decision estimators in their first-visit form for action values.
