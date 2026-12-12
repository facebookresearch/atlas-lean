# Left regular denominators make the numerator map injective

Let $R$ be a unital ring, not necessarily commutative, and let $S$ carry left Ore data as a multiplicative submonoid of $R$. Assume every $s\in S$ is left regular in the following sense: $sx=0$ for $x\in R$ forces $x=0$. Then $R\to S^{-1}R$, $r\mapsto 1^{-1}r$, is injective. The regularity condition is on multiplication by denominators on the **left**; no condition that every element of $R$ be regular is imposed.

## Sources

- Zoran Škoda, [*Noncommutative localization in noncommutative geometry*](https://arxiv.org/pdf/math/0403276v2), arXiv:math/0403276v2 (1 March 2005), §4.11, p. 18, and the opening of the proof of Theorem 4.17, p. 21, for equality of images of numerators after multiplication on the left by a denominator; §5.4, p. 22, for the associated annihilation condition in rings.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [OreLocalization.numeratorHom_inj](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/OreLocalization/Ring.lean#L192 "OreLocalization.numeratorHom_inj").
