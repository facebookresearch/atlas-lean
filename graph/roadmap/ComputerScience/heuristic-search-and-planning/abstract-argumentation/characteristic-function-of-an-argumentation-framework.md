# The characteristic function of an argumentation framework is monotone

Let $\mathrm{AF}=(\mathrm{AR},\mathit{attacks})$ be an [argumentation framework](abstract-argumentation-framework.md). Its *characteristic function* is $F_{\mathrm{AF}} : 2^{\mathrm{AR}} \to 2^{\mathrm{AR}}$, $F_{\mathrm{AF}}(S) = \{A : A \text{ is acceptable with respect to } S\}$. Then:

1. a conflict-free set $S$ is admissible if and only if $S \subseteq F_{\mathrm{AF}}(S)$;
2. $F_{\mathrm{AF}}$ is monotone with respect to inclusion; hence, by the Knaster–Tarski theorem, its least fixed point exists.

## Proof

If $S$ is conflict-free, then so is $F_{\mathrm{AF}}(S)$: if $A, A' \in F_{\mathrm{AF}}(S)$ and $A$ attacks $A'$, then some $B \in S$ attacks $A$, so some $B' \in S$ attacks $B$, contradicting that $S$ is conflict-free. Part 1 follows, since $S$ is admissible exactly when it is conflict-free and each member is acceptable with respect to $S$. For part 2, an argument acceptable with respect to $S$ is acceptable with respect to every superset of $S$. The set of subsets of $\mathrm{AR}$ is a complete lattice, so the least fixed point of a monotone map on it exists.

## Depends on

- [Least fixed point of a monotone map](../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/lfp.md)
- [Abstract argumentation frameworks and admissible sets](abstract-argumentation-framework.md)

## Proof depends on

- [Complete lattice](../../../Order/lattices-boolean-algebras/complete-lattice.md)
- [The least fixed point of a monotone map on a complete lattice](../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/is-least-lfp.md)

## Sources

- P. M. Dung, "On the acceptability of arguments and its fundamental role in nonmonotonic reasoning, logic programming and n-person games", *Artificial Intelligence* 77(2) (1995), 321–357, doi:[10.1016/0004-3702(94)00041-X](https://doi.org/10.1016/0004-3702(94)00041-X), §2.2: Definition 16 (characteristic function), Lemma 18 with its proof, Lemma 19.
