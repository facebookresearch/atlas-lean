# Optimal stochastic policies of a finite episodic MDP

Let $M$ be an episodic Markov
decision process with a finite set of states $S$, a finite nonempty set of actions $A$ and horizon
$H$, with rewards $r_h(x, a) \in [0, 1]$ and transition probabilities $P_h(x' \mid x, a)$, and let
$V^\pi_h$ be the values of its stochastic Markov policies $\pi$ (`stochValue`). Then some
stochastic Markov policy $\pi^*$ is optimal: $V^\pi_h(x) \le V^{\pi^*}_h(x)$ for every policy
$\pi$, stage $h = 1, \ldots, H + 1$ and state $x$. So $V^{\pi^*}_h(x)$ is the optimal value
$V^*_h(x) = \sup_\pi V^\pi_h(x)$ for every stage $h$ and state $x$, $V^*_{H+1} = 0$, and the
suboptimality of every policy $\pi$ from every state $x$ is
$\mathrm{SubOpt}(\pi; x) = V^{\pi^*}_1(x) - V^\pi_1(x)$. The stages are numbered from $0$, as in
`stochValue`.

## Sources

- Y. Jin, Z. Yang and Z. Wang, *Is Pessimism Provably Efficient for Offline RL?*, ICML 2021, PMLR 139:5084–5096; arXiv:2012.15085v3, Section 2.1, which writes $\pi^*$ and $V^*_h$ for the optimal policy and value functions and states $V^*_{H+1} = 0$ with the Bellman optimality equation (2.5), and $\mathrm{SubOpt}(\pi; x) = V^{\pi^*}_1(x) - V^\pi_1(x)$ (equation (2.6)); it does not prove that an optimal policy exists.
