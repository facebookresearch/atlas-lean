# Existence of separated coverings

Let $G$ be a countable group and $E\subseteq G$ a finite nonempty set. There is a [separated covering set](separated-covering-sets.md) $T$ for $E$ for which the enlarged shape can be chosen as $E'=EE^{-1}$:

$$
(tE)_{t\in T}\text{ are pairwise disjoint},\qquad
G=\bigcup_{t\in T}tEE^{-1}.
$$


## Proof sketch

Enumerate $G$ and greedily retain an element whenever its translate of $E$ is disjoint from all translates retained earlier. Every element is either retained or rejected because its translate meets a retained translate. Thus for every $g\in G$ some $t\in T$ satisfies $gE\cap tE\ne\varnothing$. Writing $ge=tf$ with $e,f\in E$ gives $g=tfe^{-1}\in tEE^{-1}$. The disjointness is preserved at every stage. A finite enumeration gives the same construction for finite groups.

## Depends on

- [Separated covering sets](separated-covering-sets.md)

## Proof depends on

None beyond a countable enumeration and the greedy construction above.

## Sources

- T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem: old and new*, [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2), §5.3, existence argument following Example 5.14. The source uses a maximal disjoint family obtained by Zorn's lemma; countability permits the explicit greedy construction given here.
