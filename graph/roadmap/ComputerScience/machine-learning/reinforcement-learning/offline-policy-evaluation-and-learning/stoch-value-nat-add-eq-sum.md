# Values of a finite episodic MDP are expected sums of rewards

Let $M$ be an episodic Markov
decision process with a finite set of states $S$, a finite set of actions $A$ and horizon $k + H$,
for $k, H \in \mathbb{N}$, with rewards $r_h(x, a) \in [0, 1]$ and transition probabilities
$P_h(x' \mid x, a)$, let $\pi = (\pi_h)_{h=1}^{k+H}$ be a stochastic Markov policy, with values
$V^\pi_h$ (`stochValue`, defined by the backward recursion $V^\pi_{k+H+1} = 0$,
$V^\pi_h(x) = \sum_a \pi_h(a \mid x)\,(r_h(x, a) + \sum_{x'} P_h(x' \mid x, a)\, V^\pi_{h+1}(x'))$),
and let $x \in S$. Started in $x$ at the stage $k + 1$, the policy generates the states and
actions $x_{k+1} = x, a_{k+1}, x_{k+2}, \ldots, a_{k+H}, x_{k+H+1}$ with $a_h \sim
\pi_h(\cdot \mid x_h)$ and $x_{h+1} \sim P_h(\cdot \mid x_h, a_h)$, so that each sequence has the
probability $\mathbf{1}_{x_{k+1} = x} \prod_{h=k+1}^{k+H} \pi_h(a_h \mid x_h)\,
P_h(x_{h+1} \mid x_h, a_h)$. Then $V^\pi_{k+1}(x)$ is the expected sum of the rewards from the
stage $k + 1$ on:

$$V^\pi_{k+1}(x) = \sum_{x_{k+1}, a_{k+1}, \ldots, a_{k+H}, x_{k+H+1}}
\mathbf{1}_{x_{k+1} = x} \Big(\prod_{h=k+1}^{k+H} \pi_h(a_h \mid x_h)\,
P_h(x_{h+1} \mid x_h, a_h)\Big) \sum_{h=k+1}^{k+H} r_h(x_h, a_h)
= \mathbb{E}_\pi\Big[\sum_{h=k+1}^{k+H} r_h(s_h, a_h) \Bigm| s_{k+1} = x\Big].$$

The horizon is written $k + H$ to name the stage $k + 1$ and the $H$ stages from it on; for a
horizon $H'$ and a stage $1 \le j \le H' + 1$, take $k = j - 1$ and $H = H' - j + 1$. Stages are
numbered from $0$: `Fin.natAdd k h` is the stage $k + h + 1$, and the sequence is indexed from $0$.

## Sources

- Y. Jin, Z. Yang and Z. Wang, *Is Pessimism Provably Efficient for Offline RL?*, ICML 2021, PMLR 139:5084–5096; arXiv:2012.15085v3, Section 2.1, which defines $V^\pi_h(x)$ as this expected sum (equation (2.1)) and states the Bellman equation that defines `stochValue` here.
