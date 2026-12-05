/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Algebra.Homology.HomotopyCategory.HomComplexProduct
import Mathlib.Algebra.DirectSum.Ring
import Lean.Elab.Tactic.Omega

/-!
# Graded rings of Hom-complex cohomology classes

The independently descended cocycle product supplies Mathlib's native GRing data for
the integer-graded family of self cohomology classes. The resulting ring has the native
DirectSum carrier. Multiplication first applies its right argument, as native End
multiplication does; no multiplication is transported from an Ext chart.
-/

noncomputable section

universe u v

open CategoryTheory
open scoped DirectSum

namespace CochainComplex.HomComplex.CohomologyClass

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The integer-graded self cohomology classes form native graded-ring data. The
multiplication is the already descended raw quotient product in native End order. -/
noncomputable instance instGRing (K : CochainComplex C ℤ) :
    DirectSum.GRing (fun n : ℤ => CohomologyClass K K n) := by
  letI : GradedMonoid.GMul (fun n : ℤ => CohomologyClass K K n) :=
    ⟨fun {i j} α β => β.comp α (add_comm j i)⟩
  letI : GradedMonoid.GOne (fun n : ℤ => CohomologyClass K K n) :=
    ⟨mk (Cocycle.ofHom (𝟙 K))⟩
  exact {
    mul {i j} α β := GradedMonoid.GMul.mul α β
    one := GradedMonoid.GOne.one
    mul_zero {i j} α := by
      change (0 : CohomologyClass K K j).comp α (add_comm j i) = 0
      exact zero_comp α (add_comm j i)
    zero_mul {i j} β := by
      change β.comp (0 : CohomologyClass K K i) (add_comm j i) = 0
      exact comp_zero β (add_comm j i)
    mul_add {i j} α β γ := by
      change (β + γ).comp α (add_comm j i) =
        β.comp α (add_comm j i) + γ.comp α (add_comm j i)
      exact add_comp β γ α (add_comm j i)
    add_mul {i j} α β γ := by
      change γ.comp (α + β) (add_comm j i) =
        γ.comp α (add_comm j i) + γ.comp β (add_comm j i)
      exact comp_add γ α β (add_comm j i)
    one_mul x := by
      rcases x with ⟨i, α⟩
      change GradedMonoid.mk (0 + i)
        (α.comp (mk (Cocycle.ofHom (𝟙 K))) (add_comm i 0)) =
        GradedMonoid.mk i α
      dsimp only [GradedMonoid.mk]
      apply Sigma.ext (zero_add i)
      simpa only [zero_add] using (heq_of_eq (comp_mk_id α))
    mul_one x := by
      rcases x with ⟨i, α⟩
      change GradedMonoid.mk (i + 0)
        ((mk (Cocycle.ofHom (𝟙 K))).comp α (add_comm 0 i)) =
        GradedMonoid.mk i α
      dsimp only [GradedMonoid.mk]
      apply Sigma.ext (add_zero i)
      simpa only [add_zero] using (heq_of_eq (mk_id_comp α))
    mul_assoc x y z := by
      rcases x with ⟨i, α⟩
      rcases y with ⟨j, β⟩
      rcases z with ⟨k, γ⟩
      change GradedMonoid.mk ((i + j) + k)
        (γ.comp (β.comp α (add_comm j i)) (add_comm k (i + j))) =
        GradedMonoid.mk (i + (j + k))
          ((γ.comp β (add_comm k j)).comp α (add_comm (j + k) i))
      dsimp only [GradedMonoid.mk]
      apply Sigma.ext (add_assoc i j k)
      simpa only [add_assoc] using (heq_of_eq
        (comp_assoc γ β α (add_comm k j) (add_comm j i)
          (show k + j + i = i + (j + k) by omega)).symm)
    gnpow := GradedMonoid.GMonoid.gnpowRec
    gnpow_zero' := GradedMonoid.GMonoid.gnpowRec_zero
    gnpow_succ' := GradedMonoid.GMonoid.gnpowRec_succ
    natCast n := n • mk (Cocycle.ofHom (𝟙 K))
    natCast_zero := by simp
    natCast_succ n := by simp [succ_nsmul]
    intCast z := z • mk (Cocycle.ofHom (𝟙 K))
    intCast_ofNat n := by simp
    intCast_negSucc_ofNat n := by simp
  }

variable {K : CochainComplex C ℤ}

/-- Multiplication of homogeneous classes is computed by composing their actual
cocycle representatives, with the right representative applied first. -/
@[simp]
theorem graded_mul_mk {a b : ℤ} (x : Cocycle K K a) (y : Cocycle K K b) :
    DirectSum.of (fun n : ℤ => CohomologyClass K K n) a (mk x) *
        DirectSum.of (fun n : ℤ => CohomologyClass K K n) b (mk y) =
      DirectSum.of (fun n : ℤ => CohomologyClass K K n) (a + b)
        (mk (y.comp x (add_comm b a))) := by
  rw [DirectSum.of_mul_of]
  change DirectSum.of _ (a + b) ((mk y).comp (mk x) (add_comm b a)) = _
  rw [comp_mk]

/-- The unit of the native direct-sum ring is the homogeneous class of the actual
identity complex map in degree zero. -/
theorem graded_one :
    (1 : ⨁ n : ℤ, CohomologyClass K K n) =
      DirectSum.of (fun n : ℤ => CohomologyClass K K n) 0
        (mk (Cocycle.ofHom (𝟙 K))) := rfl

end CochainComplex.HomComplex.CohomologyClass
