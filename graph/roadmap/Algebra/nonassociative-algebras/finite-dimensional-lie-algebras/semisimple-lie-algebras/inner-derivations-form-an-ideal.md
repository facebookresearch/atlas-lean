# The inner derivations form an ideal of the derivation algebra

Let $L$ be a Lie algebra over a commutative ring $R$. Its $R$-linear derivations form a Lie algebra $\operatorname{Der}_R(L)$ under the commutator bracket. The image of $L\to\operatorname{Der}_R(L)$, $x\mapsto(y\mapsto[x,y])$, is a Lie ideal of $\operatorname{Der}_R(L)$.

## Sources

- J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013), <https://www.jmilne.org/math/CourseNotes/LAG.pdf>: Chapter I, §4, Lemma 4.21 and its proof, p. 46, with the derivation algebra recalled on p. 45 and inner derivations defined in §1, p. 15; under the convention of §4 that all Lie algebras are finite-dimensional over a field of characteristic $0$ (p. 40).

## Remarks

Milne treats finite-dimensional Lie algebras over a field of characteristic zero. His proof computes $[D, \operatorname{ad} x] = \operatorname{ad}(D(x))$ for every derivation $D$ and every $x \in \mathfrak g$. P. Etingof, *Lie groups and Lie algebras*, lecture notes, arXiv:2201.09397v6 (2026), <https://arxiv.org/abs/2201.09397v6>, makes the same computation on pp. 88–89.

Mathlib proves both facts for a Lie algebra over any commutative ring: [LieDerivation.lie_der_ad_eq_ad_der](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/AdjointAction/Derivation.lean#L76 "LieDerivation.lie_der_ad_eq_ad_der") gives the identity, and [LieDerivation.ad_isIdealMorphism](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/AdjointAction/Derivation.lean#L82 "LieDerivation.ad_isIdealMorphism") says that the image of $x \mapsto \operatorname{ad} x$ is an ideal of the Lie algebra of derivations.
