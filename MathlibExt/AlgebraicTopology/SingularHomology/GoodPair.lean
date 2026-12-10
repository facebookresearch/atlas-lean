/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.EilenbergSteenrod.GoodPair
public import MathlibExt.AlgebraicTopology.SingularHomology.IntegerExactness
public import MathlibExt.AlgebraicTopology.SingularHomology.IntegerExcision
public import MathlibExt.AlgebraicTopology.SingularHomology.IntegerHomotopy
public import MathlibExt.AlgebraicTopology.SingularHomology.IntegerGrading

/-!
# Singular homology of a good pair

For a good pair `(X, A)` and the quotient map `q : X → X/A`, the map
`q_* : Hₙ(X, A; R) → Hₙ(X/A, A/A; R)` on relative singular homology is an isomorphism, for
coefficients in any abelian group `R`. The quotient is described by any quotient map `q`
whose fibres are `A` and the singletons of points outside `A`, and `A/A` is the point
`q(A)`.

## Main results

* `AlgebraicTopology.isIso_relativeSingularHomology_map_collapse_of_isGoodPair`
* `AlgebraicTopology.isIso_relativeSingularHomologyℤ_map_collapse_of_isGoodPair`: the
  integral case.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Proposition 2.22,
  p. 124. Page numbers here are those of that edition.
-/

@[expose] public section

open CategoryTheory Limits Set Topology

universe w u

namespace AlgebraicTopology

/-- **The relative singular homology of a good pair is that of the quotient pair.** Let
$(X, A)$ be a good pair, let $q \colon X \to Y$ be a quotient map with $q(x) = q(y)$ exactly
when $x = y$ or both $x$ and $y$ lie in $A$, so that $Y$ is the quotient space $X/A$ and
$q(A)$ is the point $A/A$, and let $R$ be an abelian group. Then for every $n \ge 0$ the map
$q_* \colon H_n(X, A; R) \to H_n(Y, q(A); R)$ induced by $q$ as a map of pairs on relative
singular homology with coefficients in $R$ is an isomorphism.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Proposition 2.22, first isomorphism, p. 124, for integral coefficients. -/
theorem isIso_relativeSingularHomology_map_collapse_of_isGoodPair [UnivLE.{w, u}]
    (R : AddCommGrpCat.{u}) (n : ℕ) {X Y : TopCat.{w}} (q : X ⟶ Y) (hq : IsQuotientMap q)
    {A : Set X} (hA : IsGoodPair A) (hker : ∀ x y, q x = q y ↔ x = y ∨ (x ∈ A ∧ y ∈ A)) :
    IsIso ((relativeSingularHomologyFunctor AddCommGrpCat.{u} R n).map
      (TopPair.ofSubsetHom q (mapsTo_image q A))) := by
  have h := TopPair.HomologyTheoryData.isIso_map_collapse_of_isGoodPair
    (singularHomologyIntData AddCommGrpCat.{u} R) (n : ℤ) q hq hA hker
  rw [← NatIso.naturality_1 (relativeSingularHomologyNatToIntIso AddCommGrpCat.{u} R n)]
  have : IsIso ((relativeSingularHomologyIntFunctor AddCommGrpCat.{u} R (n : ℤ)).map
      (TopPair.ofSubsetHom q (mapsTo_image q A))) := h
  infer_instance

/-- **The integral relative singular homology of a good pair is that of the quotient
pair.** Let $(X, A)$ be a good pair and let $q \colon X \to Y$ be a quotient map with
$q(x) = q(y)$ exactly when $x = y$ or both $x$ and $y$ lie in $A$, so that $Y$ is the
quotient space $X/A$ and $q(A)$ is the point $A/A$. Then for every $n \ge 0$ the map
$q_* \colon H_n(X, A; \mathbb{Z}) \to H_n(Y, q(A); \mathbb{Z})$ induced by $q$ as a map of
pairs on relative singular homology with integer coefficients is an isomorphism.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Proposition 2.22, first isomorphism, p. 124. -/
theorem isIso_relativeSingularHomologyℤ_map_collapse_of_isGoodPair (n : ℕ)
    {X Y : TopCat.{0}} (q : X ⟶ Y) (hq : IsQuotientMap q) {A : Set X} (hA : IsGoodPair A)
    (hker : ∀ x y, q x = q y ↔ x = y ∨ (x ∈ A ∧ y ∈ A)) :
    IsIso ((relativeSingularHomologyFunctor AddCommGrpCat.{0} (AddCommGrpCat.of ℤ) n).map
      (TopPair.ofSubsetHom q (mapsTo_image q A))) :=
  isIso_relativeSingularHomology_map_collapse_of_isGoodPair (AddCommGrpCat.of ℤ) n q hq hA hker

end AlgebraicTopology
