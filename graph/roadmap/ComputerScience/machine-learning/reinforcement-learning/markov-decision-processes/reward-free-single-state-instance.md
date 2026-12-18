# Single-state hard family for reward-free exploration

Let $n$ and $A$ be positive integers, let $H\ge 2$ be an integer, and let $\eta>0$. Write $[m]=\{1,\ldots,m\}$ for a positive integer $m$. The single-state hard family consists of episodic MDPs with horizon $H$, state set $\{0\}\cup[2n]$, action set $[A]$, and deterministic initial state $0$. For each action $a\in[A]$, choose a probability vector $q(\cdot,a)$ on $[2n]$ such that

$$
\left|q(s,a)-\frac{1}{2n}\right|\le \frac{\eta}{2n}\qquad(s\in[2n]).
$$

Taking action $a$ at $0$ leads to $s\in[2n]$ with probability $q(s,a)$. Each state in $[2n]$ transitions to itself with probability one under any action. For each vector $\nu\in[0,1]^{2n}$, the reward function $r_\nu$ pays zero at $0$ and pays $\nu_s$ at $s\in[2n]$, regardless of the action. The transition and reward rules do not depend on the stage.

## Depends on

- [Episodic Markov decision process with stage-dependent transitions](../bandits-and-exploration/online-regret-and-exploration/episodic-mdp-with-stage-dependent-transitions.md)

## Proof depends on

None.

## Sources

- C. Jin, A. Krishnamurthy, M. Simchowitz, and T. Yu, "Reward-Free Exploration for Reinforcement Learning", ICML (2020), PMLR 119, Section 4.1, equation (6) and the surrounding construction. https://proceedings.mlr.press/v119/jin20d/jin20d.pdf
