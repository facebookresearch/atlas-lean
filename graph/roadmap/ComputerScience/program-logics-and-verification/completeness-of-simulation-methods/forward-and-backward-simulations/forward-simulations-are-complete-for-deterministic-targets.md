# Forward simulations are complete for deterministic targets

If $B$ is a deterministic automaton and $A \le_{\ast T} B$, then there is a [forward simulation](forward-simulations-are-sound.md) from $A$ to $B$. One is the relation that relates a state $s$ of $A$ to the state of $B$ reached by the trace of each finite execution of $A$ leading to $s$.

## Depends on

- [Untimed automata](untimed-automata.md)
- [Execution traces](execution-traces.md)
- [Finite trace inclusion](finite-trace-inclusion.md)
- [Determinism of untimed automata](determinism.md)
- [Forward simulations are sound for trace inclusion](forward-simulations-are-sound.md)

## Proof depends on

None.

## Sources

- N. Lynch and F. Vaandrager, *Forward and Backward Simulations, Part I: Untimed Systems*, [author version of 31 October 1994](https://groups.csail.mit.edu/tds/papers/Lynch/IC95.pdf), §3.2, Theorem 3.11. Published in [*Information and Computation* 121(2), 214–233 (1995)](https://doi.org/10.1006/inco.1995.1134) (not read; unverified).
