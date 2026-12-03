/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialObject.CosimplicialCupAssociativity
public import MathlibExt.Algebra.Category.Grp.MonoidalPreadditive
public import MathlibExt.Algebra.Homology.GradedPairingHomology
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Monoidal.Limits.Colimits

/-!
# Cohomology naturality of coface-compatible front/back pairings

For cosimplicial abelian groups, a coface-compatible comparison of signed front/back
pairings induces the corresponding natural cohomology pairing. The generic coface and
cup constructions are imported separately from the abelian-group and homology structure.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
universe s
open CategoryTheory CategoryTheory.Limits AlgebraicTopology MonoidalCategory
open scoped TensorProduct
namespace AlgebraicTopology.CosimplicialCup

section Homology

variable {A A' B B' D D' : CosimplicialObject AddCommGrpCat.{s}}

set_option backward.isDefEq.respectTransparency.types false in
/-- Let A,A′,B,B′,D,D′ be cosimplicial abelian groups with coface comparisons a,b,c. Let P and Q be
signed cochain pairings of their alternating complexes, with components given by front/back
formulas from degreewise maps m_n and m′_n. Assume (a_n⊗b_n) ≫ m′_n = m_n ≫ c_n for every n. For
p,q ∈ ℕ, the induced cohomology pairings satisfy (H^p(Alt(a))⊗H^q(Alt(b))) ≫ Q_H = P_H ≫
H^{p+q}(Alt(c)), as maps H^p(Alt(A))⊗_ℤH^q(Alt(B)) → H^{p+q}(Alt(D′)). -/
theorem pairHomology_cofaceComparison
    (a : CofaceComparison A A') (b : CofaceComparison B B')
    (c : CofaceComparison D D')
    (P : HomologicalComplex.CochainGradedPairing
      (AlternatingCofaceMapComplex.obj A) (AlternatingCofaceMapComplex.obj B)
      (AlternatingCofaceMapComplex.obj D))
    (Q : HomologicalComplex.CochainGradedPairing
      (AlternatingCofaceMapComplex.obj A') (AlternatingCofaceMapComplex.obj B')
      (AlternatingCofaceMapComplex.obj D'))
    (m : ∀ n, A.obj (SimplexCategory.mk n) ⊗ B.obj (SimplexCategory.mk n) ⟶
      D.obj (SimplexCategory.mk n))
    (m' : ∀ n, A'.obj (SimplexCategory.mk n) ⊗ B'.obj (SimplexCategory.mk n) ⟶
      D'.obj (SimplexCategory.mk n))
    (hP : ∀ p q, P.pair p q = awPair A B D m p q (p + q) rfl)
    (hQ : ∀ p q, Q.pair p q = awPair A' B' D' m' p q (p + q) rfl)
    (hm : ∀ n, (a.app n ⊗ₘ b.app n) ≫ m' n = m n ≫ c.app n)
    (p q : ℕ) :
    (HomologicalComplex.homologyMap a.alternatingMap p ⊗ₘ
        HomologicalComplex.homologyMap b.alternatingMap q) ≫ Q.pairHomology p q =
      P.pairHomology p q ≫
        HomologicalComplex.homologyMap c.alternatingMap (p + q) := by
  apply HomologicalComplex.CochainGradedPairing.pairHomology_naturality P Q
    a.alternatingMap b.alternatingMap c.alternatingMap
  intro i j
  change P.pair i j ≫ c.app (i + j) = (a.app i ⊗ₘ b.app j) ≫ Q.pair i j
  rw [hP i j, hQ i j]
  exact (awPair_cofaceComparison a b c m m' hm i j (i + j) rfl).symm

end Homology

end AlgebraicTopology.CosimplicialCup
