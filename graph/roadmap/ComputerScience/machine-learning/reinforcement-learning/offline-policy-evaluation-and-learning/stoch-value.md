# Value of a stochastic policy in an episodic MDP

Let $M$ be an episodic Markov decision
process with a finite set of states $S$, a finite set of actions $A$ and horizon $H$, with rewards
$r_h(x, a) \in [0, 1]$ and transition probabilities $P_h(x' \mid x, a)$ at the stages
$h = 1, \ldots, H$, and let $\pi = (\pi_h)_{h=1}^{H}$ be a stochastic Markov policy, which gives
each stage $h$ and state $x$ a probability vector $\pi_h(\cdot \mid x)$ on $A$. The values
$V^\pi_h : S \to \mathbb{R}$ of $\pi$, for $h = 1, \ldots, H + 1$, are defined backwards by
$V^\pi_{H+1} = 0$ and

$$V^\pi_h(x) = \sum_{a \in A} \pi_h(a \mid x)\, (\mathbb{B}_h V^\pi_{h+1})(x, a),$$

where $(\mathbb{B}_h f)(x, a) = r_h(x, a) + \sum_{x' \in S} P_h(x' \mid x, a)\, f(x')$ is the
Bellman operator of stage $h$, the undiscounted Q-value of the Markov decision process of that
stage. The stages are numbered from $0$: `stochValue M π h` is $V^\pi_{h+1}$, and `Fin.last H` is
the stage $H + 1$.

## Sources

- Y. Jin, Z. Yang and Z. Wang, *Is Pessimism Provably Efficient for Offline RL?*, ICML 2021, PMLR 139:5084–5096; arXiv:2012.15085v3, Section 2.1, which defines $V^\pi_h(x)$ as the expected sum $\mathbb{E}_\pi[\sum_{i=h}^{H} r_i(s_i, a_i) \mid s_h = x]$ along the trajectory that $\pi$ generates (equation (2.1)) and derives this recursion from it, with the Bellman operator of equation (2.4); here the recursion is the definition.
