# The inner derivations form an ideal of the derivation algebra

Let $L$ be a Lie algebra over a commutative ring $R$. Its $R$-linear derivations form a Lie algebra $\operatorname{Der}_R(L)$ under the commutator bracket. The image of $L\to\operatorname{Der}_R(L)$, $x\mapsto(y\mapsto[x,y])$, is a Lie ideal of $\operatorname{Der}_R(L)$.

## Sources

- J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013), <https://www.jmilne.org/math/CourseNotes/LAG.pdf>: Chapter I, §4, Lemma 4.21 and its proof, p. 46, with the derivation algebra recalled on p. 45 and inner derivations defined in §1, p. 15; under the convention of §4 that all Lie algebras are finite-dimensional over a field of characteristic $0$ (p. 40).

## Remarks

Milne treats finite-dimensional Lie algebras over a field of characteristic zero (Chapter I, §4, pp. 40, 46). P. Etingof, *Lie groups and Lie algebras*, arXiv:2201.09397v6 (2026), <https://arxiv.org/abs/2201.09397v6>, §17.3, pp. 88–89, treats the inclusion for a Lie algebra with trivial center.

Over a commutative ring, the ideal statement is [LieDerivation.ad_isIdealMorphism](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/AdjointAction/Derivation.lean#L82 "LieDerivation.ad_isIdealMorphism"); for the bracket with an inner derivation see [LieDerivation.lie_der_ad_eq_ad_der](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/AdjointAction/Derivation.lean#L76 "LieDerivation.lie_der_ad_eq_ad_der").
