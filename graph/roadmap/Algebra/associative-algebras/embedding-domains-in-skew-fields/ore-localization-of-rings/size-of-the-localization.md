# Cardinality of a left Ore localization with left regular denominators

Let $R$ be a unital ring and $S$ a multiplicative submonoid supplied with left Ore denominator data. Assume $sx=0$ implies $x=0$ whenever $s\in S$ and $x\in R$. The sets underlying $R$ and its left localization have the same cardinality:

$$
 |S^{-1}R|=|R|.
$$

This is equality of cardinals, not a claim that the numerator homomorphism is surjective or that the rings are isomorphic.

## Sources

- Zoran Škoda, [*Noncommutative localization in noncommutative geometry*](https://arxiv.org/pdf/math/0403276v2), arXiv:math/0403276v2 (1 March 2005), §4.11, p. 18, and Theorem 4.17, p. 21, for equality of numerators and the representation of fractions by pairs. The cardinality conclusion under left regularity is the pinned result, not a count stated in those passages.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [OreLocalization.cardinalMk](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/OreLocalization/Cardinality.lean#L27 "OreLocalization.cardinalMk").
