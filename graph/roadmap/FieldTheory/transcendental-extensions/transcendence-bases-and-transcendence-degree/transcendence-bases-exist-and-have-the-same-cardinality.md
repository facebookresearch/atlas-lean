# Transcendence bases exist and any two have the same cardinality

Let $E/F$ be a field extension. Then $E$ has a transcendence basis over $F$, and any two transcendence bases of $E$
over $F$ have the same cardinality, whether they are finite or infinite.

## Depends on

- [Transcendence basis](transcendence-basis.md)

## Proof depends on

- [A transcendence basis between an independent set and a generating set](transcendence-basis-between-an-independent-set-and-a-generating-set.md)
- [Transitivity of integrality](../../../RingTheory/integral-extensions/integrality-transitive.md)

## Remarks

- The existence clause is also the last sentence of
  [Every algebraically independent set extends to a transcendence basis](algebraically-independent-set-extends-to-a-transcendence-basis.md).
- Mathlib's [`IsTranscendenceBasis.lift_cardinalMk_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AlgebraicIndependent/TranscendenceBasis.lean#L428 "IsTranscendenceBasis.lift_cardinalMk_eq")
  proves the equality of cardinalities for an algebra without zero divisors over a nontrivial commutative ring,
  with transcendence bases defined as maximal algebraically independent families.

## Sources

- The Stacks Project, Section 9.26 (Transcendence), Lemma 9.26.3, Tag 030F,
  <https://stacks.math.columbia.edu/tag/030F> (read 10 December 2026; the tag last changed in commit acb43a4,
  22 June 2022).
