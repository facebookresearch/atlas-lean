# Binary-tree embedding for reward-free exploration

Let $d\ge 0$, $A\ge 2$, and $H\ge d+2$ be integers, and set $n=2^d$. Take a complete rooted binary tree whose root has depth zero and whose $n$ leaves at depth $d$ are labeled by $x\in[n]$. The states of the embedded episodic MDP are the tree vertices and $2n$ additional, distinct absorbing states indexed by $s\in[2n]$. The horizon is $H$, the action set is $[A]$, and the episode starts at the root. At a nonleaf vertex, action $1$ goes to the left child, and every other action goes to the right child. At tree leaf $x$, action $a$ leads to absorbing state $s$ with probability $q_x(s,a)$, where each $q_x$ is a transition array from the single-state hard family with parameter $\eta=1/(4H)$. All tree leaves use the same set of absorbing states. For each $x\in[n]$ and $\nu\in[0,1]^{2n}$, the reward $r_{x,\nu}$ is $1$ at tree leaf $x$, is $\nu_s$ at absorbing state $s$, and is zero at every other tree vertex. Neither the transition rules nor these action-independent rewards vary by stage.

## Depends on

- [Episodic Markov decision process with stage-dependent transitions](../bandits-and-exploration/online-regret-and-exploration/episodic-mdp-with-stage-dependent-transitions.md)
- [Single-state hard family for reward-free exploration](reward-free-single-state-instance.md)

## Proof depends on

None.

## Sources

- C. Jin, A. Krishnamurthy, M. Simchowitz, and T. Yu, "Reward-Free Exploration for Reinforcement Learning", ICML (2020), PMLR 119, Section 4.2 and Figure 2. https://proceedings.mlr.press/v119/jin20d/jin20d.pdf
