# Positive roots counted with multiplicity are bounded by coefficient sign variation

Let $R$ be a commutative ring with identity and a strict linear ring order, and let $P\in R[X]$. Let $Z_+(P)$ count the positive entries of the root multiset of $P$ **in $R$**, with repetitions. Let $V(P)$ count adjacent sign changes in the coefficient list after removal of zeros. Then

$$Z_+(P)\le V(P).$$

For $P=0$ the root multiset in this statement is empty by convention, so both sides are zero. This convention is about the multiset, not the set of points where the zero polynomial evaluates to zero.

## Sources

- R. D. Arthan, [*Descartes’ Rule of Signs by an Easy Induction*](https://arxiv.org/pdf/0710.1881v2), arXiv:0710.1881v2 (14 October 2007), p. 1, Theorem 1, for the upper bound on positive real roots of a nonzero real polynomial, counted with multiplicity. The theorem in the cited paper also gives a parity assertion over the reals; parity is not part of the pinned inequality.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.roots_countP_pos_le_signVariations](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/RuleOfSigns.lean#L345 "Polynomial.roots_countP_pos_le_signVariations").
