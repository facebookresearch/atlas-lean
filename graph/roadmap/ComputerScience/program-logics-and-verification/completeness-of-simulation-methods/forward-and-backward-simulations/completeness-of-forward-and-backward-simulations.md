# Completeness of forward and backward simulations

If $A \le_{\ast T} B$, then there is an automaton $C$ with a [forward simulation](forward-simulations-are-sound.md) from $A$ to $C$ and a [backward simulation](backward-simulations-are-sound.md) from $C$ to $B$; if moreover $B$ has finite invisible nondeterminism, the backward simulation can be chosen image-finite.

Here $A$, $B$ and $C$ are untimed automata over one common set $E$ of external actions, and their state sets may differ: [Finite trace inclusion](finite-trace-inclusion.md) and [Automata and trace inclusion](automata-and-trace-inclusion.md) compare automata over the same set of external actions.

One may take for $C$ the canonical automaton of the finite traces of $A$. Its states are the finite traces of $A$, its only start state is the empty word, and its external actions are those of $A$. It has no internal steps: there is a step $\beta' \xrightarrow{a}_C \beta$ exactly when $a$ is an external action and $\beta = \beta' a$. It is a deterministic forest with the same finite traces as $A$.

## Depends on

- [Untimed automata](untimed-automata.md)
- [Execution traces](execution-traces.md)
- [Finite trace inclusion](finite-trace-inclusion.md)
- [Determinism of untimed automata](determinism.md)
- [Finite invisible nondeterminism](finite-invisible-nondeterminism.md)
- [Forests of executions](forests.md)
- [Forward simulations are sound for trace inclusion](forward-simulations-are-sound.md)
- [Backward simulations are sound for trace inclusion](backward-simulations-are-sound.md)

## Proof depends on

- [Forward simulations are complete for deterministic targets](forward-simulations-are-complete-for-deterministic-targets.md)
- [Backward simulations are complete for forest sources](backward-simulations-are-complete-for-forest-sources.md)

## Sources

- N. Lynch and F. Vaandrager, *Forward and Backward Simulations, Part I: Untimed Systems*, [author version of 31 October 1994](https://groups.csail.mit.edu/tds/papers/Lynch/IC95.pdf), §2.3, p. 9 (canonical automata, Lemma 2.9) and §3.4, Theorem 3.22, p. 16. Published in [*Information and Computation* 121(2), 214–233 (1995)](https://doi.org/10.1006/inco.1995.1134) (not read; unverified).
