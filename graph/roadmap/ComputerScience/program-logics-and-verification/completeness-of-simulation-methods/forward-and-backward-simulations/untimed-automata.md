# Untimed automata

An *untimed automaton* $A$ has a set $S$ of states, a nonempty subset of $S$ of start states and a set $E$ of external actions. Its labels are the elements of $E$ together with one distinct internal action $\tau$.

The steps of $A$ form an arbitrary relation $R \subseteq S \times (E \cup \{\tau\}) \times S$. Write $s \xrightarrow{a}_A t$ for $(s,a,t) \in R$. The set $E$ and the relation $R$ may each be empty.

## Sources

- N. Lynch and F. Vaandrager, *Forward and Backward Simulations, Part I: Untimed Systems*, [author version of 31 October 1994](https://groups.csail.mit.edu/tds/papers/Lynch/IC95.pdf), §2.1, p. 6. Published in [*Information and Computation* 121(2), 214–233 (1995)](https://doi.org/10.1006/inco.1995.1134) (not read; unverified).
