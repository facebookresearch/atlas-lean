# The inner derivations form an ideal of the derivation algebra

Let $k$ be a field of characteristic $0$ and $\mathfrak g$ a finite-dimensional Lie algebra over $k$. A *derivation* of $\mathfrak g$ is a $k$-linear map $D \colon \mathfrak g \to \mathfrak g$ with $D([x, y]) = [D(x), y] + [x, D(y)]$ for all $x, y \in \mathfrak g$. The derivations form a Lie algebra $\operatorname{Der}_k(\mathfrak g)$ under the bracket $[D, D'] = D \circ D' - D' \circ D$. For $x \in \mathfrak g$ the map $\operatorname{ad} x \colon y \mapsto [x, y]$ is a derivation; the derivations of this form are called *inner*. Then the inner derivations $\{\operatorname{ad} x : x \in \mathfrak g\}$ form an ideal of $\operatorname{Der}_k(\mathfrak g)$.

## Depends on

- [Ideal of a Lie algebra](../../lie-algebra-ideal.md)
- [Field](../../../rings-and-fields/field.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Lie algebra](../solvable-and-nilpotent-lie-algebras/lie-algebra.md)

## Sources

- J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013), <https://www.jmilne.org/math/CourseNotes/LAG.pdf>: Chapter I, §4, Lemma 4.21 and its proof, p. 46, with the derivation algebra recalled on p. 45 and inner derivations defined in §1, p. 15; under the convention of §4 that all Lie algebras are finite-dimensional over a field of characteristic $0$ (p. 40).

## Remarks

Milne's proof computes $[D, \operatorname{ad} x] = \operatorname{ad}(D(x))$ for every derivation $D$ and every $x \in \mathfrak g$. P. Etingof, *Lie groups and Lie algebras*, lecture notes, arXiv:2201.09397v6 (2026), <https://arxiv.org/abs/2201.09397v6>, makes the same computation on pp. 88–89.

Mathlib proves both facts for a Lie algebra over any commutative ring: [LieDerivation.lie_der_ad_eq_ad_der](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/AdjointAction/Derivation.lean#L76 "LieDerivation.lie_der_ad_eq_ad_der") gives the identity, and [LieDerivation.ad_isIdealMorphism](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/AdjointAction/Derivation.lean#L82 "LieDerivation.ad_isIdealMorphism") says that the image of $x \mapsto \operatorname{ad} x$ is an ideal of the Lie algebra of derivations.
