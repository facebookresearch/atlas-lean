# Initial states of reachability outlines

Let $S=[S_1\parallel\cdots\parallel S_n]$ have $n\ge 1$ components and natural-number state tuples $s\in\Sigma$. Let $p,q\subseteq\Sigma$ and suppose every terminating execution of $S$ from $p$ ends in $q$. Use the [history instrumentation](history-instrumentation.md) and the [reachability outlines](reachable-state-annotations.md) $A_i$ built from $p$, for $1\le i\le n$.

Let $e$ code the empty history and let $r_{0,i}$ be the first assertion of $A_i$. Initialization puts every original state in $p$ into all the entry assertions at once:

$$\{(e,s)\mid s\in p\}\subseteq\bigcap_{i=1}^n r_{0,i}.$$

## Depends on

- [History instrumentation of parallel components](history-instrumentation.md)
- [Reachable states at component control points](reachable-state-annotations.md)
- [Partial correctness for interleaved computations](../parallel-valid.md)

## Proof depends on

- [Auxiliary variables of a parallel program](auxiliary-variables-of-a-parallel-program.md)
- [Owicki–Gries proof system with auxiliary variables](owicki-gries-system-with-auxiliary-variables.md)

## Sources

- L. Prensa Nieto, *Completeness of the Owicki-Gries System for Parameterized Parallel Programs*, IPDPS 2001, IEEE, [author copy](https://www-sop.inria.fr/lemme/Leonor.Prensa/publications/Compl.ps.gz), §3, condition (a), and §3.2 (author copy, pp. 5–6), which takes the fixed-program conditions from the completeness construction for the original system.
