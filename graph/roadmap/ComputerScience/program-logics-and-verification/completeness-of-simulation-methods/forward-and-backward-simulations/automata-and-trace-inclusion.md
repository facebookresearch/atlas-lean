# Automata and trace inclusion

Let $A$ and $B$ be untimed automata with a common set of external actions but possibly different state sets. Write $A \le_T B$ when every trace of $A$, finite or infinite, is a trace of $B$:

$$
\mathit{traces}(A) \subseteq \mathit{traces}(B).
$$

See [Untimed automata](untimed-automata.md) and [Execution traces](execution-traces.md).

## Related definitions

- [Finite trace inclusion](finite-trace-inclusion.md)
- [Moves of untimed automata](moves.md)
- [Determinism of untimed automata](determinism.md)
- [Finite invisible nondeterminism](finite-invisible-nondeterminism.md)
- [Forests of executions](forests.md)

## Sources

- N. Lynch and F. Vaandrager, *Forward and Backward Simulations, Part I: Untimed Systems*, [author version of 31 October 1994](https://groups.csail.mit.edu/tds/papers/Lynch/IC95.pdf), §2.1, p. 6. Published in [*Information and Computation* 121(2), 214–233 (1995)](https://doi.org/10.1006/inco.1995.1134) (not read; unverified).
