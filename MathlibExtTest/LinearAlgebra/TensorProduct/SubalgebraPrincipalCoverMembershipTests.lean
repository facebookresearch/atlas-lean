/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.ZMod.Basic
import MathlibExt.LinearAlgebra.TensorProduct.SubalgebraPrincipalCoverMembership

/-! The principal opens defined by `2` and `3` cover `Spec ℤ`. For the subalgebra
of pairs congruent modulo six, the two localizations detect different discrepancies. -/

open scoped TensorProduct

noncomputable section

namespace SubalgebraPrincipalCoverMembershipTests

private abbrev A := ℤ × ℤ
private def left (p : ℕ) : A →ₐ[ℤ] ZMod p :=
  ((Int.castRingHom (ZMod p)).comp (RingHom.fst ℤ ℤ)).toIntAlgHom
private def right (p : ℕ) : A →ₐ[ℤ] ZMod p :=
  ((Int.castRingHom (ZMod p)).comp (RingHom.snd ℤ ℤ)).toIntAlgHom
private abbrev P := (left 6).equalizer (right 6)
private abbrev S (d : ℤ) := Localization.Away d

local instance : Module ℤ A := Algebra.toModule
local instance : Module ℤ (↥P) := Algebra.toModule
local instance (d : ℤ) : Module ℤ (S d) := Algebra.toModule

private abbrev extension (d : ℤ) := Algebra.TensorProduct.map (AlgHom.id ℤ (S d)) P.val
private abbrev cover : Finset ℤ := {2, 3}

private theorem cover_generates : Ideal.span (cover : Set ℤ) = ⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  have h₃ : (3 : ℤ) ∈ Ideal.span (cover : Set ℤ) := Ideal.subset_span (by decide)
  have h₂ : (2 : ℤ) ∈ Ideal.span (cover : Set ℤ) := Ideal.subset_span (by decide)
  exact sub_mem h₃ h₂

private abbrev inverseDenominator (d : ℤ) : S d :=
  IsLocalization.mk' (S d) 1 (⟨d, 1, pow_one d⟩ : Submonoid.powers d)

private theorem liftScaled (d : ℤ) (a : A) (b : P) (hb : b.val = algebraMap ℤ A d * a) :
    extension d (inverseDenominator d ⊗ₜ[ℤ] b) = (1 : S d) ⊗ₜ[ℤ] a := by
  change inverseDenominator d ⊗ₜ[ℤ] b.val = _
  have hi : algebraMap ℤ (S d) d * inverseDenominator d = 1 :=
    (IsLocalization.mk'_spec' (S d) 1
      (⟨d, 1, pow_one d⟩ : Submonoid.powers d)).trans (map_one _)
  have hbal : (1 : S d) ⊗ₜ[ℤ] (algebraMap ℤ A d) =
      (algebraMap ℤ (S d) d) ⊗ₜ[ℤ] (1 : A) :=
    (Algebra.TensorProduct.algebraMap_apply' (A := S d) (B := A) d).symm.trans
      (Algebra.TensorProduct.algebraMap_apply (R := ℤ) (A := S d) (B := A) d)
  calc
    inverseDenominator d ⊗ₜ[ℤ] b.val =
        ((1 : S d) ⊗ₜ[ℤ] algebraMap ℤ A d) * (inverseDenominator d ⊗ₜ[ℤ] a) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hb]
    _ = (1 : S d) ⊗ₜ[ℤ] a := by
      rw [hbal, Algebra.TensorProduct.tmul_mul_tmul, hi, one_mul]

private def commonMultiple : P :=
  ⟨(6, 0), (AlgHom.mem_equalizer _ _ _).mpr (by change (6 : ZMod 6) = 0; decide)⟩

-- The two fractions give different literal preimages in the respective extension ranges.
example : (1 : S 2) ⊗ₜ[ℤ] ((3, 0) : A) ∈ P.baseChange (S 2) :=
  ⟨inverseDenominator 2 ⊗ₜ[ℤ] commonMultiple, liftScaled 2 (3, 0) commonMultiple rfl⟩

example : (1 : S 3) ⊗ₜ[ℤ] ((2, 0) : A) ∈ P.baseChange (S 3) :=
  ⟨inverseDenominator 3 ⊗ₜ[ℤ] commonMultiple, liftScaled 3 (2, 0) commonMultiple rfl⟩

private theorem absent (d : ℤ) (q : ℕ) (hq : q ∣ 6) (hd : IsUnit (d : ZMod q))
    (a : A) (ha : left q a ≠ right q a) : (1 : S d) ⊗ₜ[ℤ] a ∉ P.baseChange (S d) := by
  let f : S d →ₐ[ℤ] ZMod q :=
    { __ := IsLocalization.Away.lift d hd
      commutes' := IsLocalization.Away.lift_eq d hd }
  let eL : S d ⊗[ℤ] A →ₐ[ℤ] ZMod q :=
    Algebra.TensorProduct.lift f (left q) (fun _ _ ↦ Commute.all _ _)
  let eR : S d ⊗[ℤ] A →ₐ[ℤ] ZMod q :=
    Algebra.TensorProduct.lift f (right q) (fun _ _ ↦ Commute.all _ _)
  have he (x : S d ⊗[ℤ] P) : eL (extension d x) = eR (extension d x) := by
    induction x using TensorProduct.inductionOn with
    | tmul c b =>
      change f c * left q b.val = f c * right q b.val
      have hb := congrArg (ZMod.castHom hq (ZMod q))
        ((AlgHom.mem_equalizer (left 6) (right 6) b.val).mp b.property)
      have hl : ZMod.castHom hq (ZMod q) (left 6 b.val) = left q b.val := by
        change ZMod.castHom hq (ZMod q) ((b.val.1 : ℤ) : ZMod 6) = (b.val.1 : ZMod q)
        exact map_intCast _ _
      have hr : ZMod.castHom hq (ZMod q) (right 6 b.val) = right q b.val := by
        change ZMod.castHom hq (ZMod q) ((b.val.2 : ℤ) : ZMod 6) = (b.val.2 : ZMod q)
        exact map_intCast _ _
      rw [hl, hr] at hb
      rw [hb]
    | add x y hx hy => simp only [map_add, hx, hy]
  rintro ⟨x, hx⟩
  have h := he x
  change extension d x = (1 : S d) ⊗ₜ[ℤ] a at hx
  rw [hx] at h
  change f 1 * left q a = f 1 * right q a at h
  rw [map_one, one_mul, one_mul] at h
  exact ha h

-- Modulo three remains visible away from two, while modulo two remains visible away from three.
example : (1 : S 2) ⊗ₜ[ℤ] ((2, 0) : A) ∉ P.baseChange (S 2) :=
  absent 2 3 (by decide) (IsUnit.of_mul_eq_one 2 (by decide)) (2, 0) (by decide)

example : (1 : S 3) ⊗ₜ[ℤ] ((3, 0) : A) ∉ P.baseChange (S 3) :=
  absent 3 2 (by decide) (IsUnit.of_mul_eq_one 1 (by decide)) (3, 0) (by decide)

private def compatible : P :=
  ⟨(7, 1), (AlgHom.mem_equalizer _ _ _).mpr (by change (7 : ZMod 6) = 1; decide)⟩

-- One compatible pair has actual lifts on the two patches, separately from the membership test.
example : (∀ d ∈ cover, (1 : S d) ⊗ₜ[ℤ] compatible.val ∈ P.baseChange (S d)) ∧
    compatible.val ∈ P := by
  have hlocal : ∀ d ∈ cover, (1 : S d) ⊗ₜ[ℤ] compatible.val ∈ P.baseChange (S d) :=
    fun d _ ↦ ⟨(1 : S d) ⊗ₜ[ℤ] compatible, rfl⟩
  exact ⟨hlocal, (Subalgebra.mem_iff_forall_tmul_mem_baseChange_away P _ _
    cover_generates).mpr hlocal⟩

end SubalgebraPrincipalCoverMembershipTests
