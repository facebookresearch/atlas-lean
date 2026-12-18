# Interference freedom of reachability outlines

Let $S=[S_1\parallel\cdots\parallel S_n]$ have $n\ge 1$ components and natural-number state tuples $s\in\Sigma$. Let $p,q\subseteq\Sigma$ and suppose every terminating execution of $S$ from $p$ ends in $q$. Use the [history instrumentation](history-instrumentation.md) and the [reachability outlines](reachable-state-annotations.md) $A_i$ built from $p$, for $1\le i\le n$.

The outlines are [interference free](../proof-outlines-and-interference-freedom.md). For distinct $i,j\in\{1,\ldots,n\}$, let $r$ be any assertion of $A_i$, including a loop invariant or the final postcondition. For each atomic action of $A_j$ let $D$ be its entry assertion, $B$ the set of extended states enabling its guard and $f$ its state transformation. Use the whole extended state space for $B$ when the action is unguarded. Then

$$u\in r\cap D\cap B\quad\Longrightarrow\quad f(u)\in r$$

for every extended state $u$.

## Depends on

- [History instrumentation of parallel components](history-instrumentation.md)
- [Reachable states at component control points](reachable-state-annotations.md)
- [Partial correctness for interleaved computations](../parallel-valid.md)
- [Proof outlines and interference freedom](../proof-outlines-and-interference-freedom.md)
- [Interference freedom](../interference-free-2.md)

## Proof depends on

- [Auxiliary variables of a parallel program](auxiliary-variables-of-a-parallel-program.md)
- [Owicki–Gries proof system with auxiliary variables](owicki-gries-system-with-auxiliary-variables.md)

## Sources

- L. Prensa Nieto, *Completeness of the Owicki-Gries System for Parameterized Parallel Programs*, IPDPS 2001, IEEE, [author copy](https://www-sop.inria.fr/lemme/Leonor.Prensa/publications/Compl.ps.gz), §3, condition (c), and §3.2 (author copy, pp. 5–6), which takes the fixed-program conditions from the completeness construction for the original system.
