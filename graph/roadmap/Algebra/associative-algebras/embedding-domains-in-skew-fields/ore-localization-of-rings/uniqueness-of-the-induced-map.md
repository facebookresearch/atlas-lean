# A homomorphism out of the localization is determined on numerators

Let $R,T$ be unital semirings and let $S$ be a left Ore denominator submonoid of $R$. Fix a unital semiring homomorphism $f:R\to T$ and a monoid homomorphism $u:S\to T^\times$ with $u(s)=f(s)$ after inclusion of the units into $T$. Let $\widetilde f:S^{-1}R\to T$ be their induced homomorphism. If a unital semiring homomorphism $g:S^{-1}R\to T$ satisfies $g(1^{-1}r)=f(r)$ for every $r\in R$, then $g=\widetilde f$. Agreement is required on all numerators; there is no separate hypothesis about the values of $g$ on inverse denominators.

## Sources

- Zoran Škoda, [*Noncommutative localization in noncommutative geometry*](https://arxiv.org/pdf/math/0403276v2), arXiv:math/0403276v2 (1 March 2005), §4.6, p. 16, and Proposition 4.16 with its proof, p. 20, for the uniqueness of the map extending the original one; Theorem 5.6, pp. 22–24, for rings. The pinned theorem is for unital semiring homomorphisms.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [OreLocalization.universalHom_unique](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/OreLocalization/Ring.lean#L165 "OreLocalization.universalHom_unique").
