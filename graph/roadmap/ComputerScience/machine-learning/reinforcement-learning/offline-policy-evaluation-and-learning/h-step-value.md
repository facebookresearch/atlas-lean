# H-step discounted value of a stationary stochastic policy

Let $M$ be a Markov decision
process with finitely many states $S$ and actions $A$, mean rewards $R(s, a) \in \mathbb{R}$ and
transition probabilities $P(s' \mid s, a)$ that are nonnegative and sum to $1$ over $s'$, let
$\gamma \in \mathbb{R}$, let $\mu$ be a probability mass function on $S$, let $\pi$ be a stationary
stochastic policy and let $H \in \mathbb{N}$. Read $\pi$ as the history-dependent policy that, after
any history ending in a state $s$, draws its action from $\pi(\cdot \mid s)$. The $H$-step value of
$\pi$ is

$$
v^{\pi, H} = \sum_{s \in S} \mu(s) \, V^{\pi}_{H}(s),
$$

where $V^{\pi}_{H}(s)$ is the $H$-step discounted return of $\pi$ from $s$: the expectation of
$\sum_{t=1}^{H} \gamma^{t-1} R(s_t, a_t)$ over the histories
$(s_1, a_1, s_2, \ldots, a_H, s_{H+1})$ with $s_1 = s$, drawn from the trajectory law of $\pi$
started at $s$, which gives such a history the mass
$\prod_{t=1}^{H} \pi(a_t \mid s_t) \, P(s_{t+1} \mid s_t, a_t)$.

## Sources

- N. Jiang and L. Li, *Doubly Robust Off-policy Value Evaluation for Reinforcement Learning*, ICML 2016, arXiv:1511.03722v3, §3.1, Eq. (1), which takes $\gamma \in [0, 1]$ and writes the value as $\mathbb{E}_{\tau \sim (\mu, \pi)}\big[\sum_{t=1}^{H} \gamma^{t-1} r_t\big]$ for rewards $r_t$ with conditional mean $R(s_t, a_t)$ given $(s_t, a_t)$.
