# Transcendence degree is additive in towers

Let $k \subseteq K \subseteq L$ be a tower of field extensions $L/K/k$. Then

$$
\operatorname{trdeg}_k(L) = \operatorname{trdeg}_K(L) + \operatorname{trdeg}_k(K),
$$

an equality of cardinals, with the sum of cardinals on the right.

## Depends on

- [Transcendence degree](transcendence-degree.md)

## Proof depends on

- [Transcendence basis](transcendence-basis.md)
- [Transcendence bases exist and any two have the same cardinality](transcendence-bases-exist-and-have-the-same-cardinality.md)

## Remarks

- Mathlib's [`trdeg_add_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AlgebraicIndependent/TranscendenceBasis.lean#L544 "trdeg_add_eq")
  proves the additivity for a tower of commutative rings with injective algebra maps, the bottom ring nontrivial and
  the top one without zero divisors, for its own transcendence degree (see
  [Transcendence degree](transcendence-degree.md)).

## Sources

- The Stacks Project, Section 9.26 (Transcendence), Lemma 9.26.5, Tag 030H,
  <https://stacks.math.columbia.edu/tag/030H> (read 10 December 2026; the tag last changed in commit 9cee969,
  23 January 2022).
