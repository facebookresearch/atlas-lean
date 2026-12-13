# Episodic Markov decision process with stage-dependent transitions

Let $\mathcal{S}$ be a
countable set of states and $\mathcal{A}$ a finite set of actions, either of which may be empty,
and let $H \in \mathbb{N}$ be a horizon, $H = 0$ included. An episodic Markov decision process
$M(\mathcal{S}, \mathcal{A}, H, \{r_h\}, \{P_h\})$ with horizon $H$ and stage-dependent
transitions consists, for each of its stages $h = 0, \dots, H - 1$, of a deterministic reward
$r_h : \mathcal{S} \times \mathcal{A} \to [0, 1]$ and of transition probabilities
$P_h(\cdot \mid s, a)$, a probability mass function on $\mathcal{S}$ for each pair
$(s, a) \in \mathcal{S} \times \mathcal{A}$.

## Remarks

*The sources' setting.* Zhou, Gu and Szepesvári write: "We denote an inhomogeneous, episodic MDP by a tuple $M = M(\mathcal{S}, \mathcal{A}, H, \{r_h\}_{h=1}^H, \{\mathbb{P}_h\}_{h=1}^H)$, where $\mathcal{S}$ is the state space and $\mathcal{A}$ is the action space, $H$ is the length of the episode, $r_h : \mathcal{S} \times \mathcal{A} \to [0, 1]$ is the deterministic reward function, and $\mathbb{P}_h$ is the transition probability function at stage $h$ so that for $s, s' \in \mathcal{S}$, $a \in \mathcal{A}$, $\mathbb{P}_h(s' \mid s, a)$ is the probability of arriving at stage $h + 1$ at state $s'$ provided that the state at stage $h$ is $s$ and action $a$ is chosen at this stage. For the sake of simplicity, we restrict ourselves to countable state space and finite action space." (Section 3, p. 5). Jin, Allen-Zhu, Bubeck and Jordan take finite sets: "We consider the setting of a tabular episodic Markov decision process, $\mathrm{MDP}(\mathcal{S}, \mathcal{A}, H, \mathbb{P}, r)$, where $\mathcal{S}$ is the set of states with $|\mathcal{S}| = S$, $\mathcal{A}$ is the set of actions with $|\mathcal{A}| = A$, $H$ is the number of steps in each episode, $\mathbb{P}$ is the transition matrix so that $\mathbb{P}_h(\cdot \mid x, a)$ gives the distribution over states if action $a$ is taken for state $x$ at step $h \in [H]$, and $r_h : \mathcal{S} \times \mathcal{A} \to [0, 1]$ is the deterministic reward function at step $h$." (Section 2, p. 4). Both number the stages $1, \dots, H$; the statement above numbers them $0, \dots, H - 1$, and it also allows empty sets and $H = 0$. The tabular model of Jin, Allen-Zhu, Bubeck and Jordan is its case of a finite set of states.

*Stationary transitions.* Azar, Osband and Munos take one transition distribution $P(\cdot \mid x, a)$ and one reward $R(x, a)$ for all the steps of an episode, and assume: "We assume $\mathcal{S}$ and $\mathcal{A}$ are finite sets with cardinalities $S$, $A$, respectively. We also assume that the immediate reward $R(x, a)$ is deterministic and belongs to the interval $[0, 1]$." (Section 2, Assumption 1, p. 3). That is the [stationary episodic Markov decision process](is-stationary.md).

*Policies and values.* The process's deterministic Markov policies and their [trajectory laws](trajectory-law.md), [values](value.md) and [action values](action-value.md), the [optimal value](optimal-value.md) and [optimal action value](optimal-action-value.md), the [Bellman equations and value bounds](value-bellman.md), the [Bellman optimality recursion and greedy optimal policies](optimal-value-bellman.md) and the [existence of optimal Markov policies](exists-value-eq-optimal-value.md) have pages of their own.

*The source's claims beyond the statement above.* Jin, Allen-Zhu, Bubeck and Jordan write: "Azar et al. [5] and Kakade et al. [12] assume equal transition matrices $\mathbb{P}_1 = \cdots = \mathbb{P}_H$; in the setting of this paper $\mathbb{P}_1, \cdots, \mathbb{P}_H$ can be entirely different. This adds a factor of $\sqrt{H}$ to their total regret." (footnote 2, p. 3).

## Sources

- D. Zhou, Q. Gu and Cs. Szepesvári, "Nearly Minimax Optimal Reinforcement Learning for Linear Mixture Markov Decision Processes", *Proceedings of the 34th Conference on Learning Theory* (COLT 2021), PMLR 134:4532–4576. Numbers from arXiv:2012.08507v2: Section 3 (p. 5, the inhomogeneous, episodic MDP on a countable state space and a finite action space). <https://arxiv.org/abs/2012.08507v2>
- C. Jin, Z. Allen-Zhu, S. Bubeck and M. I. Jordan, "Is Q-learning Provably Efficient?", *Advances in Neural Information Processing Systems 31* (NeurIPS 2018), Section 2 (p. 4, the model) and footnote 2 (p. 3, stationary versus stage-dependent transitions). [PDF](https://proceedings.neurips.cc/paper_files/paper/2018/file/d3b1fb02964aa64e257f9f26a31f72cf-Paper.pdf)
- M. G. Azar, I. Osband and R. Munos, "Minimax Regret Bounds for Reinforcement Learning", *Proceedings of the 34th International Conference on Machine Learning* (ICML 2017), PMLR 70; numbers from arXiv:1703.05449v2: Section 2 and Assumption 1 (p. 3, one transition distribution $P$ for all stages, deterministic rewards in $[0,1]$). [PDF](https://proceedings.mlr.press/v70/azar17a/azar17a.pdf)
