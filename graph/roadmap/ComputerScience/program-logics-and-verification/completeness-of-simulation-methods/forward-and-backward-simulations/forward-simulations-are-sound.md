# Forward simulations are sound for trace inclusion

A *forward simulation* from an automaton $A$ to an automaton $B$ is a relation $f$ between the states of $A$ and those of $B$ such that

1. for every start state $s$ of $A$, the set $f[s]$ of states related to $s$ contains a start state of $B$, and
2. if $s' \xrightarrow{a}_A s$ and $u' \in f[s']$, then there is $u \in f[s]$ with $u' \overset{\hat a}{\Longrightarrow}_B u$.

Write $A \le_F B$ if there is a forward simulation from $A$ to $B$. If $A \le_F B$, then $A \le_T B$: every finite or infinite trace of $A$ is a trace of $B$. The relation $\le_F$ is a preorder. Every *refinement*, a function $r$ that maps start states to start states and satisfies $r(s') \overset{\hat a}{\Longrightarrow}_B r(s)$ whenever $s' \xrightarrow{a}_A s$, is a forward simulation.

## Depends on

- [Untimed automata](untimed-automata.md)
- [Moves of untimed automata](moves.md)
- [Execution traces](execution-traces.md)
- [Automata and trace inclusion](automata-and-trace-inclusion.md)

## Proof depends on

Lynch and Vaandrager, Lemma 3.8, for transitivity.

## Sources

- N. Lynch and F. Vaandrager, *Forward and Backward Simulations, Part I: Untimed Systems*, [author version of 31 October 1994](https://groups.csail.mit.edu/tds/papers/Lynch/IC95.pdf), §3.1 (refinements) and §3.2 (forward simulations, Propositions 3.7 and 3.9, Lemma 3.8 and Theorem 3.10). Published in [*Information and Computation* 121(2), 214–233 (1995)](https://doi.org/10.1006/inco.1995.1134) (not read; unverified).
