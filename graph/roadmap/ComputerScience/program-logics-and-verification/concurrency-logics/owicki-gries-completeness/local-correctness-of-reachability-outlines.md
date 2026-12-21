# Local correctness of reachability outlines

Let $S=[S_1\parallel\cdots\parallel S_n]$ have $n\ge 1$ components and natural-number state tuples $s\in\Sigma$. Let $p,q\subseteq\Sigma$ and suppose every terminating execution of $S$ from $p$ ends in $q$. Use the [history instrumentation](history-instrumentation.md) and the [reachability outlines](reachable-state-annotations.md) $A_i$ built from $p$, for $1\le i\le n$.

For each $i$, the annotated component $S_i^\ast$ in $A_i$ is [locally correct](../owicki-gries-proof-outlines/local-correctness-of-an-outline.md) with postcondition $r_{\mathrm{end},i}$, the set of extended states reachable with component $i$ finished. Assertions are sets of extended states, and the local rules check an atomic body under its entry assertion intersected with its guard.

## Depends on

- [History instrumentation of parallel components](history-instrumentation.md)
- [Reachable states at component control points](reachable-state-annotations.md)
- [Partial correctness for interleaved computations](../parallel-valid.md)
- [Local correctness of an outline](../owicki-gries-proof-outlines/local-correctness-of-an-outline.md)
- [Local correctness](../locally-correct-2.md)

## Proof depends on

- [Auxiliary variables of a parallel program](auxiliary-variables-of-a-parallel-program.md)
- [Owicki–Gries proof system with auxiliary variables](owicki-gries-system-with-auxiliary-variables.md)

## Sources

- L. Prensa Nieto, *Completeness of the Owicki-Gries System for Parameterized Parallel Programs*, IPDPS 2001, IEEE, [author copy](https://www-sop.inria.fr/lemme/Leonor.Prensa/publications/Compl.ps.gz), §3, condition (b), and §3.2 (author copy, pp. 5–6), which takes the fixed-program conditions from the completeness construction for the original system.
