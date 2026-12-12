# The left localization collapses exactly when zero is a denominator

Let $M$ be a monoid with an absorbing zero, and $S$ a multiplicative submonoid equipped with left Ore denominator data. Write $S^{-1}M$ for the monoid of left fractions. All its elements are equal if and only if $0\in S$. Neither additive structure nor any prior assumption that $0$ and $1$ differ in $M$ is required.

## Sources

- Zoran Škoda, [*Noncommutative localization in noncommutative geometry*](https://arxiv.org/pdf/math/0403276v2), arXiv:math/0403276v2 (1 March 2005), Lemma 4.13(i), p. 19, and the construction in Theorem 4.17, pp. 21–22, for equality of classes in the monoid of left fractions. The stated test for collapse with an absorbing zero is the pinned assertion.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [OreLocalization.subsingleton_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/OreLocalization/Basic.lean#L51 "OreLocalization.subsingleton_iff").
