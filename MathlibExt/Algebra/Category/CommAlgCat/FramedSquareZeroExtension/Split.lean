/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua, Avocado
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Basic
public import Mathlib.Algebra.TrivSqZeroExt.Ideal

/-!
# The split framed square-zero extension

The trivial square-zero algebra of the base and coefficient module has
its canonical projection, kernel framing, and algebra section. Its kernel
action is multiplication by any lift of a base scalar.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CommAlgCat

variable {k : Type v} [CommRing k]

/-- The canonical split square-zero extension `S ⊕ M`. Its kernel is
Mathlib's `TrivSqZeroExt.kerIdeal`; the module identification is the
`snd`/`inr` linear equivalence, and the lift action is multiplication by
any element with the prescribed first coordinate. -/
noncomputable def FramedSquareZeroExtension.split (S : CommAlgCat.{u} k)
    (M : ModuleCat.{u} ↥S) : FramedSquareZeroExtension S M := by
  letI : Module k M.carrier := Module.compHom M.carrier (algebraMap k ↥S)
  letI : IsScalarTower k ↥S M.carrier :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : Module (↥S)ᵐᵒᵖ M.carrier :=
    Module.compHom M.carrier (RingEquiv.toOpposite ↥S).symm.toRingHom
  letI : IsCentralScalar ↥S M.carrier := ⟨fun _ _ => rfl⟩
  exact {
    E := CommAlgCat.of k (TrivSqZeroExt ↥S M.carrier)
    proj := CommAlgCat.ofHom (TrivSqZeroExt.fstHom k ↥S M.carrier)
    ker := TrivSqZeroExt.kerIdeal ↥S M.carrier
    proj_surj := TrivSqZeroExt.fst_surjective
    ker_eq := rfl
    sqZero := by
      simpa [pow_two] using TrivSqZeroExt.kerIdeal_sq ↥S M.carrier
    kerMod := inferInstance
    smul_eq_lift_mul := by
      intro s x lift hlift
      have hx := (TrivSqZeroExt.mem_kerIdeal_iff_inr _ _ x.val).mp x.property
      have hx0 : x.val.fst = 0 := by
        simpa [TrivSqZeroExt.kerIdeal] using x.property
      change lift.fst = s at hlift
      apply TrivSqZeroExt.ext
      · simp [hx0]
      · rw [hx]
        simp [hlift]
    kerIso :=
      { toFun := fun x => x.val.snd
        invFun := fun m =>
          ⟨TrivSqZeroExt.inr m,
            (TrivSqZeroExt.mem_kerIdeal_iff_inr _ _ _).2 rfl⟩
        map_add' := by simp
        map_smul' := by simp
        left_inv := by
          intro x
          apply Subtype.ext
          exact (TrivSqZeroExt.mem_kerIdeal_iff_inr _ _ x.val).mp x.property |>.symm
        right_inv := by
          intro m
          rfl } }

/-- The canonical algebra section `S → S ⊕ M`. -/
noncomputable def FramedSquareZeroExtension.splitSection (S : CommAlgCat.{u} k)
    (M : ModuleCat.{u} ↥S) : S ⟶ (FramedSquareZeroExtension.split S M).E := by
  letI : Module k M.carrier := Module.compHom M.carrier (algebraMap k ↥S)
  letI : IsScalarTower k ↥S M.carrier :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : Module (↥S)ᵐᵒᵖ M.carrier :=
    Module.compHom M.carrier (RingEquiv.toOpposite ↥S).symm.toRingHom
  letI : IsCentralScalar ↥S M.carrier := ⟨fun _ _ => rfl⟩
  exact CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom k ↥S M.carrier)

/-- The projection of the canonical square-zero extension is split by
`FramedSquareZeroExtension.splitSection`. -/
theorem FramedSquareZeroExtension.split_section (S : CommAlgCat.{u} k)
    (M : ModuleCat.{u} ↥S) :
    FramedSquareZeroExtension.splitSection S M ≫
      (FramedSquareZeroExtension.split S M).proj = 𝟙 S := by
  ext x
  simp [FramedSquareZeroExtension.splitSection, FramedSquareZeroExtension.split]

/-- Existence of a split square-zero extension, witnessed by the canonical
trivial extension. -/
theorem FramedSquareZeroExtension.exists_split (S : CommAlgCat.{u} k)
    (M : ModuleCat.{u} ↥S) :
    ∃ e : FramedSquareZeroExtension S M, ∃ s : S ⟶ e.E, s ≫ e.proj = 𝟙 S :=
  ⟨FramedSquareZeroExtension.split S M, FramedSquareZeroExtension.splitSection S M,
    FramedSquareZeroExtension.split_section S M⟩


end CommAlgCat
