# Büchi nonemptiness is equivalent to a one-scheduler test

Let $B=(Q,\Lambda,\delta,\mu,F)$ be a rational probabilistic Büchi automaton and let $M_B$ be its letter-recording MDP. For $w=\alpha_0\alpha_1\cdots\in\Lambda^\omega$, let $p_B(w)$ be the probability of visiting $F$ infinitely often in the run that starts with distribution $\mu$ and uses the transition law $\delta(q_i,\alpha_i,\cdot)$ at step $i\ge 0$ from state $q_i$.

There exists a word $w\in\Lambda^\omega$ with $p_B(w)>0$ if and only if there is a history-dependent, possibly randomized scheduler for $M_B$ with both of the following properties:

1. There is an infinite path whose letter proposition at each position $i\ge 1$ agrees with that of every infinite path under the scheduler. Positions are numbered from $0$; the initial marker at position $0$ contributes no letter.
2. Under the probability law induced by the scheduler, the event of visiting states labeled $f$ infinitely often has positive probability.

Here the path quantifiers range over executions whose every finite prefix has positive probability under the scheduler, including executions that individually have probability zero.

## Depends on

- [Letter-recording MDP of a probabilistic Büchi automaton](letter-recording-buchi-mdp.md)
- [Markov decision processes and adversaries](../../../../Logic/temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/markov-decision-processes-and-adversaries.md)
- [Adversary](../../../../Logic/temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/adversary.md)
- [History](../../../../Logic/temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/history.md)
- [Infinite Path](../../../../Logic/temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/infinite-path-2.md)
- [Discrete-time Markov chains](../../../../Logic/temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/discrete-time-markov-chains.md)

## Proof depends on

None.

## Sources

- Rayna Dimitrova, Bernd Finkbeiner and Hazem Torfah, "Probabilistic Hyperproperties of Markov Decision Processes", ATVA 2020, doi:10.1007/978-3-030-59152-6_27, arXiv:2005.03362v3, Section 3.6, both directions of the reduction in the proof of Theorem 1, p. 14.
