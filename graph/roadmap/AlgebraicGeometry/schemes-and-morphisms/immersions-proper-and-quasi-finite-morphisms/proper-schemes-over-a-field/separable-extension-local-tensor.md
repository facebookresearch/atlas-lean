# A finite separable extension with local geometric tensor product

Let $L/k$ be a finite separable extension of fields and let $\bar k$ be an algebraic
closure of $k$. If $L\otimes_k\bar k$ is local, then the structure homomorphism
$k\to L$ is an isomorphism.

## Depends on

- [Degree of a field extension](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/degree-of-a-field-extension.md)
- [Separable extensions](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-extension.md)
- [Algebraic closures](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-existence.md)
- [Local rings](../../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring.md)

## Proof depends on

- [Splitting over a separably closed field](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-extensions-over-separably-closed-field/sep-closed-alg-equiv.md),
  for $\bar k\otimes_k L$ with factors indexed by $k$-embeddings of $L$ into $\bar k$.
- [Bijectivity of the evaluation map](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-extensions-over-separably-closed-field/sep-closed-tensor-hom-bijective.md)
- [The number of embeddings equals the degree](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-extensions-over-separably-closed-field/alg-hom-card-eq-finrank-of-is-sep-closed.md)
- [A product of two nonzero rings is not local](../../../../RingTheory/local-rings/local-rings-and-residue-fields/product-of-two-nonzero-rings-is-not-local.md),
  for the factor at one embedding and the product over the remaining embeddings
  when there are at least two embeddings.

## Sources

- The Stacks Project, online edition of 19 December 2026, [Lemma 33.9.3, Tag 0BUG](https://stacks.math.columbia.edu/tag/0BUG),
  proof of (5) and the final field-extension argument in the proof of (7) (not read; unverified)
- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf),
  version 5.10, 2022, for the splitting over a field in which the minimal polynomial
  splits: proof of Proposition 8.6(c) to (a), p. 107 (not read; unverified)
- Mathlib, [IsLocalRing.not_isLocalRing_of_nontrivial_pi](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalRing/NonLocalRing.lean#L43-L51)
  for a product indexed by a set with at least two elements and with all factors nonzero,
  and [Algebra.finrank_eq_one_iff_bijective_algebraMap](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Dimension/FreeAndStrongRankCondition.lean#L291-L296)
  for the degree-one criterion.
