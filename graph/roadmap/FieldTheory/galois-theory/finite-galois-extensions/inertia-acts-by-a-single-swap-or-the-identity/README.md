# Inertia acts by a single swap or the identity

Let $R$ be a commutative ring, $S$ a commutative integral domain and $S$ an $R$-algebra. Let a group $G$ act on $S$ by semiring automorphisms commuting with the $R$-scalar action. Suppose $f\in R[X]$ splits after mapping to $S$, and that the set of its roots in $S$ has decidable equality. For a prime ideal $P$ of $S$, suppose the number of distinct roots in $S$ is at most one more than the number in $S/P$ (using the coefficient maps; the root set of a zero polynomial is taken to be empty). If $g\in G$ acts trivially modulo $P$, then its permutation of the roots in $S$ is either the identity or a transposition.

## Idea

Inertia preserves each residue class. The root-count bound leaves at most one pair of distinct roots in the same class, limiting the room for a nontrivial permutation. See the [pinned proof](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Morse.lean#L51 "Polynomial.Splits.toPermHom_apply_eq_one_or_isSwap_of_ncard_le_of_mem_inertia").

## Statements

- [The permutation of roots from an inertia element](the-permutation-of-roots-from-an-inertia-element.md) — `Polynomial.Splits.toPermHom_apply_eq_one_or_isSwap_of_ncard_le_of_mem_inertia`.
