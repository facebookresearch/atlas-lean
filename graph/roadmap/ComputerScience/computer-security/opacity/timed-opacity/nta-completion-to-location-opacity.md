# Sink completion reduces finite-word universality to location opacity

Let $A$ be a timed automaton with location set $Q$, action alphabet $\Sigma$, no silent edges, and accepting locations $F\subseteq Q$. A finite timed word is accepted if it is the trace of a finite run ending in $F$. Write $\mathrm{TW}^*(\Sigma)$ for all finite sequences of letters of $\Sigma$ paired with nonnegative, nondecreasing real time stamps, including the empty word. Form $A^+$ by retaining all of $A$, adding a fresh nonaccepting location $b$, and adding, for each $q\in Q\cup\{b\}$ and $a\in\Sigma$, an edge from $q$ to $b$ labeled $a$ with an always-true guard and no resets. Then $A$ accepts every word in $\mathrm{TW}^*(\Sigma)$ if and only if $(Q\cup\{b\})\setminus F$ is location-opaque in $A^+$ when all of $\Sigma$ is observable.

## Depends on

- [Location-based opacity for timed automata](location-based-timed-opacity.md)

## Proof depends on

None.

## Sources

- Franck Cassez, "The dark side of timed opacity", Advances in Information Security and Assurance (ISA 2009), doi:10.1007/978-3-642-02617-1_3, Section 4.1, proof of Theorem 1, equations (2)–(3).
