# A fix implies the existence of a least-squares fix

Let $D$ be a finite database satisfying its key constraints, with rigid primary keys and integer fixable attributes. Let $IC$ be a set of flexible integrity constraints. If there is a fix of $D$ with respect to $IC$, there is a fix minimizing the sum of the squared changes to the fixable entries among all such fixes. The distance uses unit weights; more than one fix can attain the minimum.

## Proof sketch

Start with one fix and use its square distance from $D$ as a bound. There are only finitely many instances within that bound with the same rigid data. At least one of them is a fix, so [the distance attains a minimum on that nonempty finite set of fixes](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Finite/Lemmas.lean#L75 "Set.exists_min_image"); fixes outside the bound are no closer.

## Depends on

- [Fixes, square distance and least-squares fixes](../least-squares-fixes-of-numerical-databases.md)

## Proof depends on

- [Finitely many instances within the distance of a fix](bounded-instances.md)

## Sources

- L. Bertossi, L. Bravo, E. Franconi and A. Lopatenko, [DBPL 2005](https://doi.org/10.1007/11601524_17), Definitions 1–2, Example 5 and Proposition 1, pp. 266–268; [arXiv:cs/0503032v3](https://arxiv.org/abs/cs/0503032v3), Appendix A.1, proof of Proposition 1.
- The same authors, [*The complexity and approximation of fixing numerical attributes in databases under integrity constraints*](https://doi.org/10.1016/j.is.2008.01.005), *Information Systems* (2008), §3, Proposition 1 and its proof.
