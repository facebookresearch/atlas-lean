# Letter-recording MDP of a probabilistic Büchi automaton

Let $B=(Q,\Lambda,\delta,\mu,F)$ be a rational probabilistic Büchi automaton: $Q$ is a finite nonempty state set, $\Lambda$ is a finite nonempty alphabet, $\delta(q,\alpha,\cdot)$ is a rational probability distribution on $Q$ for every $(q,\alpha)\in Q\times\Lambda$, $\mu$ is a rational initial distribution on $Q$, and $F\subseteq Q$ is the accepting set. Take a marker $\bot\notin\Lambda$ and an accepting proposition $f$ distinct from the letter propositions, which are named by the letters of $\Lambda$.

The letter-recording MDP $M_B$ has states $Q\times(\Lambda\cup\{\bot\})$ and actions $\Lambda$. Its initial mass at $(q,\bot)$ is $\mu(q)$, with zero mass elsewhere. For $q,q'\in Q$, $\eta\in\Lambda\cup\{\bot\}$, and $\alpha\in\Lambda$, action $\alpha$ at $(q,\eta)$ leads to $(q',\alpha)$ with probability $\delta(q,\alpha,q')$ and to no state with a different second coordinate. The label of $(q,\eta)$ contains the letter proposition $\eta$ if $\eta\in\Lambda$, and it contains $f$ exactly when $q\in F$. There are no other labels.

## Depends on

- [Markov decision processes and adversaries](../../../../Logic/temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/markov-decision-processes-and-adversaries.md)

## Proof depends on

None.

## Sources

- Rayna Dimitrova, Bernd Finkbeiner and Hazem Torfah, "Probabilistic Hyperproperties of Markov Decision Processes", ATVA 2020, doi:10.1007/978-3-030-59152-6_27, arXiv:2005.03362v3, Section 3.6, proof of Theorem 1, pp. 13–14.
