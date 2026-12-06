# Stationary episodic Markov decision process

The stage Markov decision
processes `stages : Fin H → MDP S A ℝ` of an episodic MDP are stationary, or
time-homogeneous, when one Markov decision process gives the reward and the
transition probabilities of every stage: `stages h = M₀` for all `h`, so
`P_1 = … = P_H = P` and `r_1 = … = r_H = r`.

## Sources

- C. Jin, Z. Allen-Zhu, S. Bubeck and M. I. Jordan, *Is Q-learning Provably Efficient?*, NeurIPS 2018, footnote 2; M. G. Azar, I. Osband and R. Munos, *Minimax Regret Bounds for Reinforcement Learning*, ICML 2017, PMLR 70, Section 2 and Assumption 1.
