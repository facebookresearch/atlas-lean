# Determinism of untimed automata

An untimed automaton $A$ is *deterministic* if it has exactly one start state and, for each state $s$ and each finite word $\beta$ of external actions, the set of targets $t$ with $s \overset{\beta}{\Longrightarrow}_A t$ has at most one element. This includes the empty word. The restriction is on targets, not on the number of fragments reaching them.

See [Untimed automata](untimed-automata.md) and [Moves of untimed automata](moves.md).

## Sources

- N. Lynch and F. Vaandrager, *Forward and Backward Simulations, Part I: Untimed Systems*, [author version of 31 October 1994](https://groups.csail.mit.edu/tds/papers/Lynch/IC95.pdf), §2.2, p. 7. Published in [*Information and Computation* 121(2), 214–233 (1995)](https://doi.org/10.1006/inco.1995.1134) (not read; unverified).
