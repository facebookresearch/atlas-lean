# Backward simulations are sound for trace inclusion

A *backward simulation* from an automaton $A$ to an automaton $B$ is a total relation $b$ between the states of $A$ and those of $B$, so that every state $s$ of $A$ has a nonempty image $b[s]$, such that

1. for every start state $s$ of $A$, $b[s]$ consists of start states of $B$, and
2. if $s' \xrightarrow{a}_A s$ and $u \in b[s]$, then there is $u' \in b[s']$ with $u' \overset{\hat a}{\Longrightarrow}_B u$.

Write $A \le_B B$ if there is a backward simulation from $A$ to $B$, and $A \le_{iB} B$ if there is one that is image-finite. Then

1. $A \le_B B$ implies $A \le_{\ast T} B$, and
2. $A \le_{iB} B$ implies $A \le_T B$.

Image-finiteness is needed for infinite traces: the futures of a state can be infinite, while its histories are finite executions.

## Depends on

- [Untimed automata](untimed-automata.md)
- [Moves of untimed automata](moves.md)
- [Execution traces](execution-traces.md)
- [Finite trace inclusion](finite-trace-inclusion.md)
- [Automata and trace inclusion](automata-and-trace-inclusion.md)

## Proof depends on

- [König's lemma for finitely branching graphs](../../../concurrent-systems-and-protocols/petri-nets/decision-procedures/konig-s-lemma-for-finitely-branching-graphs.md)

Lynch and Vaandrager, Lemma 3.15 and Appendix A.3, Lemma A.1, a form of König's lemma for a digraph with finitely many roots, used for the image-finite case.

## Sources

- N. Lynch and F. Vaandrager, *Forward and Backward Simulations, Part I: Untimed Systems*, [author version of 31 October 1994](https://groups.csail.mit.edu/tds/papers/Lynch/IC95.pdf), §3.3 (backward simulations, Lemma 3.15 and Theorem 3.17) and Appendix A.3 (Lemma A.1). Published in [*Information and Computation* 121(2), 214–233 (1995)](https://doi.org/10.1006/inco.1995.1134) (not read; unverified).
