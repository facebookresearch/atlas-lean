# Büchi nonemptiness is equivalent to a two-scheduler test

Let $B=(Q,\Lambda,\delta,\mu,F)$ be a rational probabilistic Büchi automaton and let $N_B$ be its two-branch MDP. For an infinite word $w=\alpha_0\alpha_1\cdots\in\Lambda^\omega$, its acceptance probability is the probability of visiting $F$ infinitely often, starting with distribution $\mu$ and using $\delta(q_i,\alpha_i,\cdot)$ at step $i\ge 0$ from state $q_i$.

Some infinite word has positive acceptance probability if and only if there exist two independently chosen history-dependent, possibly randomized schedulers $S_1,S_2$ for $N_B$ with the following properties. For every pair of infinite paths, one under $S_1$ and one under $S_2$, the first path has label $e_1$ at position $1$, the second has label $e_2$ at position $1$, and their letter propositions agree at every position $i\ge 2$. In addition, under the probability law induced by $S_2$, the event of visiting states labeled $f$ infinitely often has positive probability. Position $0$ is the initial state, and each path quantifier ranges over all infinite executions every finite prefix of which has positive probability under its own scheduler.

## Depends on

- [Letter-recording MDP of a probabilistic Büchi automaton](letter-recording-buchi-mdp.md)
- [Two-branch MDP for word generation and Büchi simulation](two-branch-buchi-mdp.md)
- [Markov decision processes and adversaries](../../../../Logic/temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/markov-decision-processes-and-adversaries.md)
- [Adversary](../../../../Logic/temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/adversary.md)
- [History](../../../../Logic/temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/history.md)
- [Infinite Path](../../../../Logic/temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/infinite-path-2.md)
- [Discrete-time Markov chains](../../../../Logic/temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/discrete-time-markov-chains.md)

## Proof depends on

None.

## Sources

- Rayna Dimitrova, Bernd Finkbeiner and Hazem Torfah, "Probabilistic Hyperproperties of Markov Decision Processes", ATVA 2020, doi:10.1007/978-3-030-59152-6_27, arXiv:2005.03362v3, Appendix B, formula and both directions of the reduction in the proof of Theorem 6, pp. 26–27.
