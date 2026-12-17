# A forward–backward construction restores the input tape

Let $T$ be a deterministic machine with a finite state set $Q$, distinct initial and halting states $q_0,q_h\in Q$, and a finite alphabet $A$ with at least two symbols. A configuration is $(q,t)\in Q\times A^{\mathbb Z}$, with the head at position $0$. The transition table is a partial function from $(Q\setminus\{q_h\})\times A$ to $Q\times A\times\{-1,0,1\}$. An entry at $(q,t_0)$ gives a new state, a replacement for $t_0$, and a displacement $d$; after replacement, the symbol at position $n+d$ becomes the symbol at position $n$ for every $n\in\mathbb Z$. The run on input $t$ starts at $(q_0,t)$ and stops when it reaches $q_h$ or when the required entry is missing. Only reaching $q_h$ counts as halting. Assume the resulting partial one-step map $\Delta$ is injective on its domain and never enters $q_0$. Assume there is a partial transition table from $Q\times A$ to $Q\times A\times\{-1,0,1\}$ that uses the same read, write, and shift convention. Its induced partial one-step map on configurations must have domain exactly the image of $\Delta$ and send $\Delta(c)$ to $c$ for every configuration $c$ in the domain of $\Delta$. Then there is a machine of the same form, with the same alphabet, a finite state set, and distinct initial and halting states, whose partial one-step map is injective on its domain and never enters its own initial state. It halts on exactly the same input tapes as $T$, finishes each halting run with its input tape unchanged, and runs indefinitely whenever $T$ runs indefinitely on the same input.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. Cardona, E. Miranda and D. Peralta-Salas, "Looking at Euler flows through a contact mirror: universality and undecidability", European Congress of Mathematics (Portorož, 2021), EMS Press, 2023, pp. 367–393, doi:10.4171/8ecm/31; arXiv:2107.09471v1, Section 3.3, proof of Lemma 3.6 and following remark, pp. 18–20, equations (3.1)–(3.3).
