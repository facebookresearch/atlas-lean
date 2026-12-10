# Suboptimality of a stochastic policy in an episodic MDP

Let $M$ be an episodic Markov
decision process with a finite set of states, a finite set of actions and horizon $H$, with
rewards $r_h(x, a) \in [0, 1]$ and transition probabilities $P_h(x' \mid x, a)$, and let
$V^\pi_h$ be the values of its stochastic Markov policies $\pi$ (`stochValue`). The suboptimality
of a policy $\pi$ from the state $x$ is

$$\mathrm{SubOpt}(\pi; x) = \sup_{\pi'} V^{\pi'}_1(x) - V^\pi_1(x),$$

the supremum running over all stochastic Markov policies $\pi'$: the optimal value from $x$ at the
first stage minus the value of $\pi$ there.

## Sources

- Y. Jin, Z. Yang and Z. Wang, *Is Pessimism Provably Efficient for Offline RL?*, ICML 2021, PMLR 139:5084–5096; arXiv:2012.15085v3, Section 2.1, equation (2.6), which writes $\mathrm{SubOpt}(\pi; x) = V^{\pi^*}_1(x) - V^\pi_1(x)$ for the optimal policy $\pi^*$.
