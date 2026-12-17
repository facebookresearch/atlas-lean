# Stagewise value gap in the linear mixture MDP lower-bound instance

Let $H\ge 3$ and $m\ge 1$ be integers, and let $\delta=1/H$ and $\Delta>0$ satisfy $3m\Delta\le\delta$. Fix $\mu_h\in\{-\Delta,\Delta\}^m$ for each $1\le h\le H$. Consider the episodic linear mixture MDP with horizon $H$, pairwise distinct states $x_1,\ldots,x_{H+2}$, initial state $x_1$, and action set $\mathcal A=\{-1,1\}^m$. The states $x_{H+1}$ and $x_{H+2}$ are absorbing. At stage $h$, from $x_i$ with $1\le i\le H$, action $a$ leads to $x_{H+2}$ with probability $\delta+\langle\mu_h,a\rangle$ and to $x_{i+1}$ otherwise, where $\langle\cdot,\cdot\rangle$ is the Euclidean inner product. The reward is $1$ at each stage whose current state is $x_{H+2}$ and $0$ otherwise. Only stages $1$ through $H$ contribute rewards.

Let $\pi$ be any policy that may randomize and use the history observed so far. Write $S_h$ and $A_h$ for the state and action at stage $h$, and set $\bar a_h^\pi=\mathbb E_\pi[A_h\mid S_h=x_h]$ under the law starting at $x_1$. This conditional expectation is defined because each step along the chain has probability at least $1-4/(3H)>0$ of advancing to the next chain state. Let $V_1^\pi(x_1)$ be the expected sum of the $H$ rewards and $V_1^{\ast}(x_1)$ its supremum over policies.

Then $V_1^{\ast}(x_1)-V_1^\pi(x_1)\ge\frac{H}{10}\sum_{h=1}^{\lfloor H/2\rfloor}\bigl(\max_{a\in\mathcal A}\langle\mu_h,a\rangle-\langle\mu_h,\bar a_h^\pi\rangle\bigr)$.

## Depends on

- [Linear mixture MDP](linear-mixture-mdp.md)

## Proof depends on

None.

## Sources

- D. Zhou, Q. Gu, and Cs. Szepesvári, "Nearly Minimax Optimal Reinforcement Learning for Linear Mixture Markov Decision Processes", Conference on Learning Theory (COLT 2021), PMLR 134:4532–4576, arXiv:2012.08507v2, Section 5.3, Figure 1 and proof sketch of Theorem 5.6; Appendix C.3, Lemma C.7, pp. 43–44.
