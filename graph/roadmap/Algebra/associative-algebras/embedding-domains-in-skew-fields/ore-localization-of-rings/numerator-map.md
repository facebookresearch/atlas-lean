# The numerator homomorphism into a left Ore localization

Let $R$ be a unital semiring, possibly noncommutative, and $S$ a submonoid of its multiplicative monoid with left Ore denominator data. The **numerator homomorphism** is the unital semiring homomorphism

$$
 \iota:R\longrightarrow S^{-1}R,\qquad r\longmapsto 1^{-1}r.
$$

Here $1^{-1}r$ denotes the left fraction with denominator $1$ and numerator $r$. This definition names the map without assuming that distinct numerators have distinct images.

## Sources

- Zoran Škoda, [*Noncommutative localization in noncommutative geometry*](https://arxiv.org/pdf/math/0403276v2), arXiv:math/0403276v2 (1 March 2005), §5.3, p. 22, and the concluding paragraph of the proof of Theorem 5.6, p. 24, for the numerator map of unital rings. The declaration also allows unital semirings.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [OreLocalization.numeratorRingHom](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/OreLocalization/Ring.lean#L105 "OreLocalization.numeratorRingHom").
