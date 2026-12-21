# Interference freedom of reachability outlines

Let $S=[S_1\parallel\cdots\parallel S_n]$ have $n\ge 1$ components and natural-number state tuples $s\in\Sigma$. Let $p,q\subseteq\Sigma$ and suppose every terminating execution of $S$ from $p$ ends in $q$. Use the [history instrumentation](history-instrumentation.md) and the [reachability outlines](reachable-state-annotations.md) $A_i$ built from $p$, for $1\le i\le n$.

The outlines are [interference free](../owicki-gries-proof-outlines/interference-freedom-of-proof-outlines.md). For distinct $i,j\in\{1,\ldots,n\}$, let $r$ be any assertion of $A_i$, including a loop invariant or the final postcondition. For each atomic action of $A_j$ let $D$ be its entry assertion, $B$ the set of extended states enabling its guard and $f$ its state transformation. Use the whole extended state space for $B$ when the action is unguarded. Then

$$u\in r\cap D\cap B\quad\Longrightarrow\quad f(u)\in r$$

for every extended state $u$.

## Depends on

- [History instrumentation of parallel components](history-instrumentation.md)
- [Reachable states at component control points](reachable-state-annotations.md)
- [Partial correctness for interleaved computations](../parallel-valid.md)
- [Interference freedom of proof outlines](../owicki-gries-proof-outlines/interference-freedom-of-proof-outlines.md)
- [Interference freedom](../interference-free-2.md)

## Proof depends on

- [Auxiliary variables of a parallel program](auxiliary-variables-of-a-parallel-program.md)
- [Owicki–Gries proof system with auxiliary variables](owicki-gries-system-with-auxiliary-variables.md)

## Expansion

Give the joint reachability step for the assertion of component $i$ and the entry of the action in component $j$. For one prescribed point in each of a nonempty set of distinct components, merge the separate witnesses with the same decoded records and final store into one execution reaching those points together. Adapt the Merging Lemma to the logging convention here: the intervening steps can include successful $\mathbf{await}\ B\ \mathbf{then}\ \mathbf{skip}\ \mathbf{end}$ and ordinary skips, not just tests. A false await guard gives no step.

## Sources

- K. R. Apt, [*Recursive Assertions and Parallel Programs*](https://ir.cwi.nl/pub/10270/10270D.pdf), Acta Informatica 15 (1981), 219–232, §4, pp. 224–226, Merging Lemma and its applications; Appendix, pp. 231–232, proof for the convention that records every executed await.
- L. Prensa Nieto, *Completeness of the Owicki-Gries System for Parameterized Parallel Programs*, IPDPS 2001, IEEE, [author copy](https://www-sop.inria.fr/lemme/Leonor.Prensa/publications/Compl.ps.gz), §§2.1 and 3.1 (pp. 3 and 5), for the atomic wait and the exception for a skip body.
- L. Prensa Nieto, *Completeness of the Owicki-Gries System for Parameterized Parallel Programs*, IPDPS 2001, IEEE, [author copy](https://www-sop.inria.fr/lemme/Leonor.Prensa/publications/Compl.ps.gz), §3, condition (c), and §3.2 (author copy, pp. 5–6), which takes the fixed-program conditions from the completeness construction for the original system.
