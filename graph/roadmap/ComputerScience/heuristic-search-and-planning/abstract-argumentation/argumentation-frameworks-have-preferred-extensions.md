# Every argumentation framework has a preferred extension

Let $\mathrm{AF}$ be an [argumentation framework](abstract-argumentation-framework.md). Every admissible set of $\mathrm{AF}$ is contained in some preferred extension. Consequently, since $\emptyset$ is admissible, $\mathrm{AF}$ has at least one preferred extension, so preferred (credulous) semantics assigns every framework at least one extension.

## Proof

Let $S$ be admissible and let $\mathcal P$ be the set of admissible sets containing $S$, ordered by inclusion. A nonempty chain of members of $\mathcal P$ is a directed family of admissible sets, so by [the complete partial order of admissible sets](admissible-sets-form-a-complete-partial-order.md) it has a least upper bound, which is admissible and contains $S$, hence is a member of $\mathcal P$ and an upper bound of the chain; $S$ bounds the empty chain. By [Zorn's lemma](../../../Order/ordered-sets/chains-directed-sets-and-maximality/zorns-lemma.md), $\mathcal P$ has a maximal element, and it is a maximal admissible set, that is, a preferred extension.

## Depends on

- [Abstract argumentation frameworks and admissible sets](abstract-argumentation-framework.md)

## Proof depends on

- [Zorn's lemma](../../../Order/ordered-sets/chains-directed-sets-and-maximality/zorns-lemma.md)
- [The admissible sets of an argumentation framework form a complete partial order](admissible-sets-form-a-complete-partial-order.md)

## Sources

- P. M. Dung, "On the acceptability of arguments and its fundamental role in nonmonotonic reasoning, logic programming and n-person games", *Artificial Intelligence* 77(2) (1995), 321–357, doi:[10.1016/0004-3702(94)00041-X](https://doi.org/10.1016/0004-3702(94)00041-X), §2.1: Theorem 11(2) (p. 327) and Corollary 12.
