# Forests of executions

An untimed automaton $A$ is a *forest* if each state $t$ is the endpoint of exactly one finite execution from a start state. This requires every state to be reachable. Uniqueness concerns the entire sequence of states and actions, including internal steps, not just the trace. A start state counts as a zero-step execution ending there.

See [Untimed automata](untimed-automata.md) and [Execution traces](execution-traces.md).

## Sources

- N. Lynch and F. Vaandrager, *Forward and Backward Simulations, Part I: Untimed Systems*, [author version of 31 October 1994](https://groups.csail.mit.edu/tds/papers/Lynch/IC95.pdf), §2.1, p. 6 (executions), and §2.2, p. 7 (forests). Published in [*Information and Computation* 121(2), 214–233 (1995)](https://doi.org/10.1006/inco.1995.1134) (not read; unverified).
