# Two-branch MDP for word generation and Büchi simulation

For a rational probabilistic Büchi automaton $B=(Q,\Lambda,\delta,\mu,F)$ with letter-recording MDP $M_B$, define an MDP $N_B$ with a fresh initial state $s_0$ and two disjoint branches. The word branch has an entry state $u$ and one distinct state $u_\alpha$ per letter $\alpha\in\Lambda$. The simulation branch is a copy of the states of $M_B$. All these states are distinct from $s_0$.

The actions are the letters and two distinct fresh actions $b_1,b_2$. At $s_0$, action $b_1$ goes to $u$ with probability one, and action $b_2$ enters the simulation branch with the initial distribution of $M_B$. Within the word branch, action $\alpha\in\Lambda$ goes to $u_\alpha$ with probability one from every state. Within the simulation branch the letter actions retain the transitions of $M_B$. All unspecified transition probabilities are zero. The initial distribution assigns probability one to $s_0$.

Use distinct entry propositions $e_1,e_2$, neither a letter nor $f$. Give $s_0$ the empty label, $u$ the label $\{e_1\}$, and each $u_\alpha$ the label $\{\alpha\}$. Retain the labels of $M_B$ in the simulation branch and add $e_2$ exactly at the copies of the states $(q,\bot)$ for $q\in Q$.

## Depends on

- [Letter-recording MDP of a probabilistic Büchi automaton](letter-recording-buchi-mdp.md)
- [Markov decision processes and adversaries](../../../../Logic/temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/markov-decision-processes-and-adversaries.md)

## Proof depends on

None.

## Sources

- Rayna Dimitrova, Bernd Finkbeiner and Hazem Torfah, "Probabilistic Hyperproperties of Markov Decision Processes", ATVA 2020, doi:10.1007/978-3-030-59152-6_27, arXiv:2005.03362v3, Appendix B, MDP construction in the proof of Theorem 6, pp. 25–26.
