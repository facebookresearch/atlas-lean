# Invertible ring modules with involution

Let $R$ be an associative unital ring. A $\mathbb Z$-module with involution over $R$ is an ordinary $(R\otimes_{\mathbb Z}R)$-module $M$ with an abelian-group involution $\sigma$ satisfying $\sigma((a\otimes b)m)=(b\otimes a)\sigma(m)$. It is invertible if $HM$ is perfect as a left $HR$-module via the first action, the second action induces an equivalence $HR\to\operatorname{End}_{HR}(HM)$, and $M$ is projective over $R$ via the first action. Here $H$ denotes Eilenberg–MacLane realization.

Via $\operatorname{Perf}(R)\simeq\operatorname{Perf}(HR)$, the associated symmetric bilinear functor is
$$B_M(X,Y)=\operatorname{hom}_{HR\otimes_{H\mathbb Z}HR}(X\otimes_{H\mathbb Z}Y,HM).$$
Its symmetry is induced by interchanging the inputs and applying $H\sigma$. Its represented duality is $D_M(X)=\operatorname{hom}_{HR}(X,HM)$ with the second $R$-action, and restricts to $\operatorname{Hom}_R(-,M)$ on finite projectives.

## Construction

Use the tensor–Hom adjunction for $HR$-modules with the two commuting actions. Perfectness of $HM$ and its endomorphism comparison give the represented duality; projectivity over $R$ gives the ordinary finite-projective duality with the residual action and double-dual transformation induced by the flip.

## Depends on

- [Ring with identity](../../../../Algebra/rings-and-fields/ring-with-identity.md)
- [Perfect complexes over a ring](../../../../RingTheory/algebraic-k-theory/constructions/perfect-complexes-over-a-ring.md)
- [Perfect symmetric bilinear functors](../duality-and-forms/perfect-symmetric-bilinear-functor.md)

## Expansion

1. Identify the transported spectral bilinear form through the derived module equivalence (88). Compute the right variable's action and the double-dual transformation from the flip, and identify the restriction of the represented duality to finite projectives.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories I: Foundations, Selecta Mathematica 29, article 10 (2023), DOI 10.1007/s00029-022-00758-2 — [publication](https://doi.org/10.1007/s00029-022-00758-2). Checked edition: Author version arXiv:2009.07223v3, 27 December 2021; numbered locators and printed pages refer to that edition. Definitions 4.2.2/4.2.4, Lemma 4.2.3 and Remark 4.2.5, p. 68; Definition 3.1.4, p. 47.
