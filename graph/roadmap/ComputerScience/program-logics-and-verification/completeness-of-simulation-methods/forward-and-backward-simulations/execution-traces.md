# Execution traces

For an untimed automaton $A$, an *execution* starts in a start state $s_0$ and follows a finite or infinite sequence of steps $s_i \xrightarrow{a_{i+1}}_A s_{i+1}$, alternating states and actions. A finite execution ends in a state and may consist of $s_0$ alone. Its *trace*, like that of an infinite execution, keeps the external actions in order and deletes precisely the occurrences of $\tau$.

The set $\mathit{traces}(A)$ consists of the following words:

- The finite part $\mathit{traces}^\ast(A)$ consists of the traces of finite executions, including the empty word. An infinite execution with only finitely many external actions contributes the finite trace of a prefix.
- An infinite word belongs exactly when some infinite execution has infinitely many external actions and these actions, in order, form that word.

See [Untimed automata](untimed-automata.md), [Fragment](../fragment.md), [Is Fragment](../is-fragment.md), [Finite traces witnessed by executions](../mem-finite-traces-iff.md) and [Traces of infinite executions](../omega-trace-mem-traces.md).

## Sources

- N. Lynch and F. Vaandrager, *Forward and Backward Simulations, Part I: Untimed Systems*, [author version of 31 October 1994](https://groups.csail.mit.edu/tds/papers/Lynch/IC95.pdf), §2.1, p. 6. Published in [*Information and Computation* 121(2), 214–233 (1995)](https://doi.org/10.1006/inco.1995.1134) (not read; unverified).
