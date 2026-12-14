# Packages and composition in state-separating proofs

In *state-separating proofs*, an [interface](interface.md) gives the answer type of each oracle query, and a [program](program.md) over an interface $I$ is a terminating adaptive computation that may call the oracles of $I$ and draw values from discrete probability distributions; no running-time restriction is imposed. A [package](package.md) with state set $S$, exported interface $E$ and imported interface $I$ is a stateful probabilistic program: it consists of an initial probability distribution of its state and, for every exported query $q$ and state $s$, a program over $I$ that returns an answer to $q$ and the next state. A package is [closed](is-closed.md) when it has no imports; a [game](game.md) is a closed package, and an [adversary](adversary.md) against an exported interface $E$ is a program over $E$ that outputs a bit. Against a game $G$, the adversary's output distribution samples the initial state of $G$ once and runs the adversary, answering each of its calls with the code of $G$ and keeping the updated state. The [distinguishing advantage](distinguishing-advantage.md) of an adversary $\mathcal{A}$ against two games $G_0$ and $G_1$ with the same exported interface is

$$\Big|\Pr[\mathcal{A} \text{ outputs } 1 \text{ against } G_0] - \Pr[\mathcal{A} \text{ outputs } 1 \text{ against } G_1]\Big|.$$

Packages compose by three operations, each specified by how the composed package answers an exported query when its imports are answered by an arbitrary stateful handler $O$:

- **Sequential composition.** For packages $P$ with state $S$, exports $E$ and imports $I$, and $Q$ with state $T$, exports $I$ and imports $J$, the package $P \circ Q$ has state $S \times T$, exports $E$ and imports $J$. Its initial state draws the initial states of $P$ and $Q$ independently, and it answers a query of $E$ as $P$ does, with the imports of $P$ answered by $Q$ run against $O$, keeping both updated states.
- **Parallel composition.** For packages $P$ with state $S$, exports $E$ and imports $I$, and $Q$ with state $T$, exports $F$ and imports $J$, the package $P \parallel Q$ has state $S \times T$ and the disjoint unions $E + F$ of exports and $I + J$ of imports. Its initial state draws those of $P$ and $Q$ independently; it answers a query of $E$ as $P$ does, against the part of $O$ for $I$, updating only the state of $P$, and a query of $F$ likewise with $Q$.
- **Replication.** For a package $P$ with state $S$, exports $E$ and imports $I$, and $m \in \mathbb{N}$, the package $\mathrm{par}_m(P)$ has as state a tuple of $m$ states of $P$, and as exports and imports $m$ session-tagged copies of $E$ and of $I$, a query $(i, q)$ being $q$ in session $i$. Its initial state draws the $m$ states independently from the initial law of $P$, and it answers $(i, q)$ as $P$ answers $q$ from the state of session $i$, against the part of $O$ for session $i$, updating only that state.

## Remarks

**The source's version.** "We assume given default initial values for all state variables, e.g. $T \leftarrow \emptyset$." (Brzuska et al., ASIACRYPT 2018, Section 2.1, Definition 1 (Pseudo-Code))

**The source's claims beyond the statement above.** "Also note that including indices in oracle names assures that instances of the same package have disjoint output interfaces which is necessary for their parallel composition." (Brzuska et al., ASIACRYPT 2018, Section 5, after Definition 16 (Multi-Instance Operator))

## Sources

- Chris Brzuska et al., "State Separation for Code-Based Game-Playing Proofs", Advances in Cryptology – ASIACRYPT 2018, 2018, Section 2 (Definitions 1, 3, 4, 6, 7 and 8) and Section 5 (Definitions 15 and 16), <https://doi.org/10.1007/978-3-030-03332-3_9>.
