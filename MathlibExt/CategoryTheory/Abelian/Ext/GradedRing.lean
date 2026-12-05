/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.DirectSum.Ring
import Lean.Elab.Tactic.Omega

/-!
# Graded rings of native self Ext classes

The native Ext product supplies Mathlib's GRing data on the natural-number-graded
family of self Ext groups. The total ring uses the native DirectSum carrier. Its
multiplication first applies the right Ext class, agreeing in degree zero with native
End multiplication. The Ext carrier universe remains independent of object and Hom
universes.
-/

noncomputable section

universe u v w

open CategoryTheory
open scoped DirectSum

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- Native self Ext composition defines graded-ring data in its original carrier
universe. The right class is composed first, in the order of native End multiplication. -/
noncomputable instance instGRing (X : C) :
    DirectSum.GRing (fun n : ℕ => Ext.{w} X X n) := by
  letI : GradedMonoid.GMul (fun n : ℕ => Ext.{w} X X n) :=
    ⟨fun {i j} α β => β.comp α (add_comm j i)⟩
  letI : GradedMonoid.GOne (fun n : ℕ => Ext.{w} X X n) :=
    ⟨mk₀ (𝟙 X)⟩
  exact {
    mul {i j} α β := GradedMonoid.GMul.mul α β
    one := GradedMonoid.GOne.one
    mul_zero {i j} α := by
      change (0 : Ext.{w} X X j).comp α (add_comm j i) = 0
      exact Ext.zero_comp X j α (i + j) (add_comm j i)
    zero_mul {i j} β := by
      change β.comp (0 : Ext.{w} X X i) (add_comm j i) = 0
      exact comp_zero β X i (i + j) (add_comm j i)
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
        (α.comp (mk₀ (𝟙 X)) (add_comm i 0)) = GradedMonoid.mk i α
      dsimp only [GradedMonoid.mk]
      apply Sigma.ext (zero_add i)
      simpa only [zero_add] using (heq_of_eq (comp_mk₀_id α))
    mul_one x := by
      rcases x with ⟨i, α⟩
      change GradedMonoid.mk (i + 0)
        ((mk₀ (𝟙 X)).comp α (add_comm 0 i)) = GradedMonoid.mk i α
      dsimp only [GradedMonoid.mk]
      apply Sigma.ext (add_zero i)
      simpa only [add_zero] using (heq_of_eq (mk₀_id_comp α))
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
    natCast n := n • mk₀ (𝟙 X)
    natCast_zero := by simp
    natCast_succ n := by simp [succ_nsmul]
    intCast z := z • mk₀ (𝟙 X)
    intCast_ofNat n := by simp
    intCast_negSucc_ofNat n := by simp
  }

variable {X : C}

/-- The ring on the zeroth graded component is identified with the native endomorphism
ring. This is the native degree-zero Ext bijection, with multiplicativity proved in
the native End order. -/
noncomputable def mk₀RingEquiv : End X ≃+* Ext.{w} X X 0 :=
  { (End.addEquiv (X := X)).trans (Ext.addEquiv₀ (X := X) (Y := X)).symm with
    map_mul' := by
      intro f g
      change mk₀ ((f * g).asHom) = (mk₀ g.asHom).comp (mk₀ f.asHom) (zero_add 0)
      simpa only [End.mul_asHom] using (mk₀_comp_mk₀ g.asHom f.asHom).symm }

/-- The degree-zero ring equivalence sends an actual endomorphism to its native
degree-zero Ext class. -/
@[simp]
theorem mk₀RingEquiv_apply (f : End X) : mk₀RingEquiv f = mk₀ f.asHom := rfl

/-- The canonical degree-zero embedding of the native endomorphism ring into the
total graded self Ext ring. Both constituent maps are actual ring maps. -/
noncomputable def endToGradedRingHom : End X →+* ⨁ n : ℕ, Ext.{w} X X n :=
  (DirectSum.ofZeroRingHom (fun n : ℕ => Ext.{w} X X n)).comp mk₀RingEquiv.toRingHom

/-- An actual endomorphism is embedded as its homogeneous native Ext class in
degree zero. -/
@[simp]
theorem endToGradedRingHom_apply (f : End X) :
    endToGradedRingHom f = DirectSum.of (fun n : ℕ => Ext.{w} X X n) 0 (mk₀ f.asHom) := rfl

/-- The degree-zero embedding is injective; no identification with an expected
algebra is an input. -/
theorem endToGradedRingHom_injective : Function.Injective (endToGradedRingHom (X := X)) := by
  intro f g h
  have h₀ : mk₀ f.asHom = mk₀ g.asHom := by
    apply DirectSum.of_injective (β := fun n : ℕ => Ext.{w} X X n) 0
    exact h
  apply mk₀RingEquiv.injective
  exact h₀

/-- Homogeneous degree-zero multiplication is ordinary morphism composition in the
native End order: the right morphism is applied first. -/
theorem graded_mk₀_mul (f g : X ⟶ X) :
    DirectSum.of (fun n : ℕ => Ext.{w} X X n) 0 (mk₀ f) *
        DirectSum.of (fun n : ℕ => Ext.{w} X X n) 0 (mk₀ g) =
      DirectSum.of (fun n : ℕ => Ext.{w} X X n) 0 (mk₀ (g ≫ f)) := by
  rw [DirectSum.of_mul_of]
  change DirectSum.of _ 0 ((mk₀ g).comp (mk₀ f) (zero_add 0)) = _
  rw [mk₀_comp_mk₀]

end CategoryTheory.Abelian.Ext
