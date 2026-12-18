# Communicating Markov decision process

Let $M$ be a Markov decision process with a finite nonempty state set $S$, a finite nonempty action set $A$ available at every state, and a probability distribution on $S$ for the next state given each current state and action. For a randomized history-dependent policy $\pi$ and an integer $t\ge 2$, write $\mathbb P_{s,t}^\pi$ for the law of the first $t$ states and the intervening actions when the initial state is $S_1=s$. The process $M$ is communicating, or strongly connected, if for every ordered pair $s,s'\in S$ there exist such a policy $\pi$ and an integer $t\ge 2$ for which

$$\mathbb P_{s,t}^\pi(S_t=s')>0.$$

## Depends on

- [History-dependent randomized policies and trajectory laws](history-dependent-randomized-policies-and-trajectory-laws.md)

## Proof depends on

None.

## Sources

- T. Lattimore and Cs. Szepesvári, Bandit Algorithms, Cambridge University Press, 2020, online author edition, Section 38.1, “Traps and the Diameter of a Markov Decision Process,” p. 515. https://tor-lattimore.com/downloads/book/book.pdf
