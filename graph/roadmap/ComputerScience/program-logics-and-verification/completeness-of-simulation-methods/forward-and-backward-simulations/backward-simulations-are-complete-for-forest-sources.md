# Backward simulations are complete for forest sources

If the automaton $A$ is a forest and $A \le_{\ast T} B$, then $A \le_B B$; if moreover $B$ has finite invisible nondeterminism, then $A \le_{iB} B$. A [backward simulation](backward-simulations-are-sound.md) relates each state $s$ of $A$, reached by a unique execution with trace $\beta$, to the states of $B$ reached by executions with trace $\beta$ none of whose proper prefixes has trace $\beta$.

## Depends on

- [Untimed automata](untimed-automata.md)
- [Execution traces](execution-traces.md)
- [Finite trace inclusion](finite-trace-inclusion.md)
- [Finite invisible nondeterminism](finite-invisible-nondeterminism.md)
- [Forests of executions](forests.md)
- [Backward simulations are sound for trace inclusion](backward-simulations-are-sound.md)

## Proof depends on

Lynch and Vaandrager, Lemma 2.2, part 2.

## Sources

- N. Lynch and F. Vaandrager, *Forward and Backward Simulations, Part I: Untimed Systems*, [author version of 31 October 1994](https://groups.csail.mit.edu/tds/papers/Lynch/IC95.pdf), §2.2, Lemma 2.2(2), and §3.3, Theorem 3.18. Published in [*Information and Computation* 121(2), 214–233 (1995)](https://doi.org/10.1006/inco.1995.1134) (not read; unverified).
