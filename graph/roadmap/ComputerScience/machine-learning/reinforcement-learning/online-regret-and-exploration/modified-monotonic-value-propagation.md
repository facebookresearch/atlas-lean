# Modified Monotonic Value Propagation

Modified Monotonic Value Propagation (MVP) is an optimistic model-based algorithm for episodic MDPs with stage-dependent transitions and random rewards. It estimates the model of each triple $(s, a, h)$ only from a doubling batch of its samples, recomputes optimistic Q-values from these estimates by backward induction whenever a batch closes, and plays the greedy policy of the current Q-values.

**Environment.** An [episodic MDP](episodic-mdp-with-stage-dependent-transitions.md) with $S$ states, $A$ actions, horizon $H$ and stage-dependent transition kernels $P_h$, written $P_{s,a,h} = P_h(\cdot \mid s, a)$, whose immediate rewards $r_h' \ge 0$ are random with distributions $R_{s,a,h}$ on $[0, H]$. Given the history and the current triple $(s_h, a_h, h) = (s, a, h)$, the pair $(r_h', s_{h+1})$ has the product law $R_{s,a,h} \otimes P_{s,a,h}$, so the reward and the next state are independent of each other and of earlier outcomes. Every trajectory has total reward $\sum_{h=1}^{H} r_h' \in [0, H]$. In each of the $K$ episodes the initial state $s_1^k$ is drawn independently from a fixed distribution $\mu$ on $\mathcal{S}$. The algorithm learns about the MDP only from the states, actions and rewards it observes, and $r_h(s, a) = \mathbb{E}[r_h']$ denotes the mean reward.

**Inputs.** The state set $\mathcal{S} = \{1, \dots, S\}$, the action set $\mathcal{A} = \{1, \dots, A\}$, the horizon $H$, the number of episodes $K$, a power of $2$, and a confidence parameter $\delta \in (0, 1)$. The constants are $c_1 = 460/9$, $c_2 = 2\sqrt{2}$, $c_3 = 544/9$ and $\delta' = \delta / (200 S A H^2 K^2)$. For a probability vector $p$ on $\mathcal{S}$ and a vector $v \in \mathbb{R}^S$ write $\mathbb{V}(p, v) = \langle p, v^2 \rangle - \langle p, v \rangle^2$, with $v^2$ the entrywise square.

**Initialization.** $Q_h(s, a) = H$ and $V_h(s) = H$ for all $(s, a, h)$; all counts and batch sums are $0$.

**Episode $k = 1, \dots, K$.**

1. The policy $\pi^k$ is greedy for the current estimates: $\pi^k_h(s) \in \arg\max_a Q_h(s, a)$.
2. For $h = 1, \dots, H$: observe $s_h^k$, take $a_h^k = \pi^k_h(s_h^k)$, receive the reward $r_h^k$ and observe $s_{h+1}^k$. For $(s, a) = (s_h^k, a_h^k)$, add $1$ to the total visit count $N^{\mathrm{all}}_h(s, a)$, and add the transition to $s_{h+1}^k$, the reward $r_h^k$ and its square $(r_h^k)^2$ to the current batch of $(s, a, h)$.
3. If after this step $N^{\mathrm{all}}_h(s, a)$ is a power of $2$, the batch of $(s, a, h)$ closes. With $N_h(s, a)$ the number of samples in the batch, set $\hat r_h(s, a)$ and $\hat\sigma_h(s, a)$ to the mean reward and the mean squared reward of the batch, and $\hat P_{s,a,h}(\tilde s)$ to the fraction of the batch's transitions that lead to $\tilde s$. Then empty the batch. Thus, when the count reaches $2^i$ with $i \ge 1$, the estimates use only the visits numbered $2^{i-1} + 1, \dots, 2^i$, and at the first visit they use that visit alone.
4. If some batch closed during the episode, recompute the estimates after its $H$ steps: set $V_{H+1} \equiv 0$ and, for $h = H, H - 1, \dots, 1$ and every pair $(s, a)$, with $n = \max\{N_h(s, a), 1\}$ and $L = \log(1/\delta')$,

    $$
    b_h(s, a) = c_1 \sqrt{\frac{\mathbb{V}(\hat P_{s,a,h}, V_{h+1})\, L}{n}} + c_2 \sqrt{\frac{\big(\hat\sigma_h(s, a) - \hat r_h(s, a)^2\big) L}{n}} + c_3 \frac{H L}{n},
    $$

    $$
    Q_h(s, a) = \min\big\{\hat r_h(s, a) + \langle \hat P_{s,a,h}, V_{h+1} \rangle + b_h(s, a),\ H\big\}, \qquad V_h(s) = \max_{a} Q_h(s, a).
    $$

Before the first batch of $(s, a, h)$ closes, its estimates are not set by the algorithm. Following the source, $\hat P_{s,a,h}$ is then the uniform vector $\frac{1}{S}\mathbf{1}$ (the source's 0-th batch); this page also takes $\hat r_h(s, a) = \hat\sigma_h(s, a) = 0$ and $b_h(s, a)$ given by the bonus formula with $n = 1$, so that $b_h(s, a) \ge c_3 H \log(1/\delta') \ge H$ and $Q_h(s, a) = H = \min\{\hat r_h(s, a) + \langle \hat P_{s,a,h}, V_{h+1}\rangle + b_h(s, a),\ H\}$, consistent with the initialization. The source leaves $\hat r$, $\hat\sigma$ and $b$ unset there; the inequality $Q_h(s, a) \le \hat r_h(s, a) + \langle \hat P_{s,a,h}, V_{h+1}\rangle + b_h(s, a)$ used in the analysis needs some such convention before the first update.

For the analysis, $\hat P^k_{s,a,h}$, $\hat r^k_h(s, a)$, $\hat\sigma^k_h(s, a)$, $b^k_h(s, a)$, $Q^k_h$ and $V^k_h$ denote these quantities before episode $k$. $N^k_h(s, a)$ denotes the size of the latest closed batch of $(s, a, h)$ before episode $k$, and $1$ if $(s, a, h)$ has not been visited.

The doubling rule changes the estimates of each triple at most $1 + \log_2 K$ times, at visit counts $1, 2, 4, \dots, K$. The modification of the original Monotonic Value Propagation of Zhang, Ji and Du is that a batch closing at count $2^i$ uses only its latest $2^{i-1}$ samples, not all $2^i$.

## Depends on

- [Episodic Markov decision process with stage-dependent transitions](episodic-mdp-with-stage-dependent-transitions.md)
- [Online episodic learning and regret](online-episodic-learning-and-regret.md)

## Background

- [Upper confidence bound value iteration (UCBVI)](upper-confidence-bound-value-iteration.md): the optimistic model-based algorithm that recomputes its estimates in every episode from all samples.

## Sources

- Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, "Settling the Sample Complexity of Online Reinforcement Learning", *Journal of the ACM* (2025), doi:10.1145/3733592, read in the accepted version arXiv:2307.13586v4, numbering of v4, numbering of v4: Section 2 with Assumption 1 (the environment), Section 3, Algorithm 1 with the bonus (19) and the update (20), and Remark 1 (the modification); the variance notation (13); the iterates listed at the start of Section 4, with the uniform 0-th batch $\hat P^{(0)}_{s,a,h}$; and the convention, stated before Section 2, that $K$ is a power of $2$. [arXiv](https://arxiv.org/abs/2307.13586v4)
