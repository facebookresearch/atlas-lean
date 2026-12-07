# Concept extensions in a branching-time interpretation

In a [temporal interpretation](ctl-dl-interpretation.md), the extension $C^{\mathcal I,w}\subseteq\Delta$ of a [concept](ctl-dl-concept.md) is evaluated recursively at each time node $w$. Use the atomic and role interpretations at $w$ for the [ALC clauses](../../alc-description-logic/concept.md): $\top$ has extension $\Delta$, negation takes complement in $\Delta$, conjunction takes intersection, and $\exists r.C$ holds of $d$ when some $r$-successor of $d$ satisfies $C$ at the same time node.

In each temporal clause the individual $d$ is held fixed. A path from $w$ is an infinite sequence $w=w_0,w_1,\ldots$ following the tree edges. As in [CTL satisfaction](../../../temporal-logic/computation-tree-logic/satisfies.md), $d$ belongs to the extension of

- $\mathsf{EX}\,C$ at $w$ iff some path from $w$ has $d\in C^{\mathcal I,w_1}$;
- $\mathsf{EG}\,C$ at $w$ iff some path from $w$ has $d\in C^{\mathcal I,w_j}$ for every $j\geq 0$;
- $\mathsf E[C\,\mathsf U\,D]$ at $w$ iff some path from $w$ has a position $j\geq 0$ at which $d\in D^{\mathcal I,w_j}$ and $d\in C^{\mathcal I,w_k}$ for every $k<j$.

The same temporal clauses interpret the operators selected as primitives in the EL fragments, using the meanings of the CTL abbreviations. In particular, $\mathsf{EF}$ asks for a path with a witnessing position $j\geq 0$, whereas $\mathsf{AG}$ requires the concept at every position of every path from $w$. Their strict versions use positions $j>0$ instead. The source uses infinite paths for existential until, whereas the linked CTL semantics uses a finite witnessing run; on these serial time trees each finite run extends to an infinite one.

## Depends on

- [Concepts of branching-time ALC and EL](ctl-dl-concept.md)
- [Temporal interpretations for branching-time ALC](ctl-dl-interpretation.md)
- [Satisfaction of CTL formulas](../../../temporal-logic/computation-tree-logic/satisfies.md)

## Proof depends on

- [Finite runs extend to infinite runs in serial systems](../../../temporal-logic/computation-tree-logic/exists-omega-run-extending-of-serial.md)

## Sources

- V. Gutiérrez-Basulto, J. C. Jung and T. Schneider, “Lightweight Description Logics and Branching Time: a Troublesome Marriage,” *KR 2014*, AAAI Press, [author copy](https://www.informatik.uni-bremen.de/tdki/research/papers/2014/GJS-KR14.pdf), PDF pp. 2–3 (§2, strict operators, paths and extension clauses) and pp. 4–5 (§4, EL and primitive temporal operators).
