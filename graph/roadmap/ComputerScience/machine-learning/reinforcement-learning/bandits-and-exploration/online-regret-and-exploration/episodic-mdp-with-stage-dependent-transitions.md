# Episodic Markov decision process with stage-dependent transitions

Let $\mathcal{S}$ be a
countable (finite or countably infinite) set of states and $\mathcal{A}$ a finite set of actions,
either of which may be empty, and let $H \in \mathbb{N}$ be a horizon, $H = 0$ included. An episodic
Markov decision process $M(\mathcal{S}, \mathcal{A}, H, \{r_h\}, \{P_h\})$ with horizon $H$ and
stage-dependent transitions consists, for each of its stages $h = 0, \dots, H - 1$, of a
deterministic reward $r_h : \mathcal{S} \times \mathcal{A} \to [0, 1]$ and of transition
probabilities $P_h(\cdot \mid s, a)$, a probability mass function on $\mathcal{S}$ for each pair
$(s, a) \in \mathcal{S} \times \mathcal{A}$.

## Remarks

The [trajectory laws of deterministic Markov policies](trajectory-law.md) and the [stationary special case](is-stationary.md) have pages of their own. For a finite set of states, so do the [values](value.md) and [action values](action-value.md) of deterministic Markov policies, the [optimal value](optimal-value.md) and the [optimal action value](optimal-action-value.md), the [Bellman equations and value bounds](value-bellman.md), the [Bellman optimality recursion and greedy optimal policies](optimal-value-bellman.md) and, for a nonempty set of actions, the [existence of optimal Markov policies](exists-value-eq-optimal-value.md). These pages number the stages $0, \dots, H - 1$.

The source's claims beyond the statement above. Zhou, Gu and Szepesvári describe an inhomogeneous episodic MDP by its state space $\mathcal{S}$, its action space $\mathcal{A}$, the episode length $H$, deterministic rewards $r_h : \mathcal{S} \times \mathcal{A} \to [0, 1]$ and, for each stage $h$, a transition function giving the probability $\mathbb{P}_h(s' \mid s, a)$ of being in state $s'$ at stage $h + 1$ when action $a$ is taken in state $s$ at stage $h$; for simplicity they take a countable state space and a finite action space (Section 3, p. 5). Jin, Allen-Zhu, Bubeck and Jordan work with a tabular episodic MDP with $S$ states, $A$ actions, $H$ steps per episode, a distribution $\mathbb{P}_h(\cdot \mid x, a)$ of the next state for each step $h \in [H]$, and deterministic rewards $r_h$ with values in $[0, 1]$ (Section 2, p. 4). They note that Azar et al. and Kakade et al. use one transition matrix for all steps, while their own transitions may differ from step to step; the reduction replacing $S$ by $SH$ multiplies the leading $\sqrt{S}$ term of the stationary regret bound by $\sqrt{H}$, ignoring logarithmic factors (footnote 2, p. 3). The source states this without proof. Azar, Osband and Munos describe an MDP by its sets of states and actions, a single transition distribution $P(\cdot \mid x, a)$, a real-valued reward function $R$ on state–action pairs and the episode length $H$ (Section 2, p. 2), and assume finite sets of states and actions and deterministic rewards $R(x, a) \in [0, 1]$ (Assumption 1, p. 3).

## Sources

- D. Zhou, Q. Gu and Cs. Szepesvári, "Nearly Minimax Optimal Reinforcement Learning for Linear Mixture Markov Decision Processes", *Proceedings of the 34th Conference on Learning Theory* (COLT 2021), PMLR 134:4532–4576. Numbers from arXiv:2012.08507v2: Section 3 (p. 5, the inhomogeneous, episodic MDP on a countable state space and a finite action space). <https://arxiv.org/abs/2012.08507v2>
- C. Jin, Z. Allen-Zhu, S. Bubeck and M. I. Jordan, "Is Q-learning Provably Efficient?", *Advances in Neural Information Processing Systems 31* (NeurIPS 2018), Section 2 (p. 4, the model) and footnote 2 (p. 3, stationary versus stage-dependent transitions). [PDF](https://proceedings.neurips.cc/paper_files/paper/2018/file/d3b1fb02964aa64e257f9f26a31f72cf-Paper.pdf)
- M. G. Azar, I. Osband and R. Munos, "Minimax Regret Bounds for Reinforcement Learning", *Proceedings of the 34th International Conference on Machine Learning* (ICML 2017), PMLR 70; numbers from arXiv:1703.05449v2: Section 2 (p. 2, one transition distribution $P$ for all stages) and Assumption 1 (p. 3, deterministic rewards in $[0,1]$). [PDF](https://proceedings.mlr.press/v70/azar17a/azar17a.pdf)
