/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.Geometry.MixedHodgeCategory

/-! # Graded quotients of a pure mixed Hodge object of type `(1, 1)` -/

noncomputable section

open CategoryTheory MathlibExt.Geometry.RationalHodgeStructures

namespace MathlibExtTest.Geometry.MixedHodgeCategory

variable {V : ModuleCat.{0} ℚ} (C : RationalComplexification V)

private theorem complexified_top : complexifiedSubspace C ⊤ = ⊤ := by
  rw [complexifiedSubspace, Submodule.top_coe, Set.image_univ]
  change Submodule.span ℂ (C.comparisonMap.range : Set C.complexSpace) = ⊤
  rw [← LinearMap.range_liftBaseChange ℂ C.comparisonMap]
  exact C.baseChange.equiv.range

private theorem complexified_bot : complexifiedSubspace C ⊥ = ⊥ := by
  simp [complexifiedSubspace, Submodule.bot_coe]

private def summand (pq : ℤ × ℤ) : Submodule ℂ C.complexSpace :=
  if pq = (1, 1) then ⊤ else ⊥

private theorem sum_summand (P : ℤ × ℤ → Prop) [DecidablePred P] :
    (⨆ (pq : ℤ × ℤ) (_ : P pq), summand C pq) = if P (1, 1) then ⊤ else ⊥ := by
  by_cases hp : P (1, 1)
  · rw [ite_eq_left hp]
    apply top_unique
    have h : summand C (1, 1) ≤ ⨆ (pq : ℤ × ℤ) (_ : P pq), summand C pq :=
      le_iSup_of_le (1, 1) (le_iSup_of_le hp le_rfl)
    simpa [summand] using h
  · rw [ite_eq_right hp]
    apply bot_unique
    refine iSup_le fun pq ↦ iSup_le fun hq ↦ ?_
    have hne : pq ≠ (1, 1) := fun h ↦ hp (h ▸ hq)
    simp [summand, hne]

private def pureOneOne : MixedHodgeStructure C where
  W m := if 2 ≤ m then ⊤ else ⊥
  monotone := by
    intro m n hmn
    by_cases hm : 2 ≤ m
    · simp [hm, hm.trans hmn]
    · simp [hm]
  W_top := ⟨2, by simp⟩
  W_bot := ⟨1, by simp⟩
  F p := if p ≤ 1 then ⊤ else ⊥
  antitone := by
    intro p q hpq
    by_cases hq : q ≤ 1
    · simp [hq, hpq.trans hq]
    · simp [hq]
  F_top := ⟨1, by simp⟩
  F_bot := ⟨2, by simp⟩
  bigrading := by
    refine ⟨summand C, ?_, ?_, ?_, ?_⟩
    · rw [iSupIndep_def]
      intro pq
      by_cases h : pq = (1, 1)
      · subst pq
        have hb : (⨆ (j : ℤ × ℤ) (_ : j ≠ ((1, 1) : ℤ × ℤ)), summand C j) = ⊥ := by
          simpa using sum_summand C (· ≠ ((1, 1) : ℤ × ℤ))
        rw [hb]
        exact disjoint_bot_right
      · simpa only [summand, ite_eq_right h] using
          (disjoint_bot_left : Disjoint (⊥ : Submodule ℂ C.complexSpace)
            (⨆ (j : ℤ × ℤ) (_ : j ≠ pq), summand C j))
    · intro k
      rw [sum_summand C (fun pq ↦ pq.1 + pq.2 ≤ k)]
      change complexifiedSubspace C (if 2 ≤ k then ⊤ else ⊥) = if 2 ≤ k then ⊤ else ⊥
      by_cases h : 2 ≤ k
      · simpa only [h, ite_true] using complexified_top C
      · simpa only [h, ite_false] using complexified_bot C
    · intro p
      exact (sum_summand C (fun pq ↦ p ≤ pq.1)).symm
    · intro pq
      by_cases h : pq = (1, 1)
      · subst pq
        simp [summand]
      · simp [summand, h]

private def P : RationalMHS := ⟨V, C, pureOneOne C⟩

private theorem subquotient_has_nonzero {K X : Type} [Field K] [AddCommGroup X] [Module K X]
    {U D : Submodule K X} (hU : U = ⊤) (hD : D = ⊥) (x : X) (hx : x ≠ 0) :
    ∃ y : U ⧸ D.comap U.subtype, y ≠ 0 := by
  have hxU : x ∈ U := hU ▸ Submodule.mem_top
  refine ⟨Submodule.Quotient.mk ⟨x, hxU⟩, fun h ↦ hx ?_⟩
  have hd : x ∈ D := (Submodule.Quotient.mk_eq_zero (D.comap U.subtype)).mp h
  exact (Submodule.mem_bot K).mp (hD ▸ hd)

private theorem subquotient_eq_zero {K X : Type} [Field K] [AddCommGroup X] [Module K X]
    {U D : Submodule K X} (h : U ≤ D) (y : U ⧸ D.comap U.subtype) : y = 0 := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective (D.comap U.subtype) y
  exact (Submodule.Quotient.mk_eq_zero (D.comap U.subtype)).mpr (h v.property)

-- At the Hodge jump, `F¹` is the whole space and `F²` is zero.
example (x : C.complexSpace) (hx : x ≠ 0) :
    ∃ y : (RationalMHS.grHodge 1).obj (P C), y ≠ 0 := by
  let U : Submodule ℂ C.complexSpace := (P C).hodge.F 1
  let D : Submodule ℂ C.complexSpace := (P C).hodge.F 2
  change ∃ y : U ⧸ D.comap U.subtype, y ≠ 0
  exact subquotient_has_nonzero rfl rfl x hx

-- Below the jump, `F⁰` and `F¹` coincide.
example (y : (RationalMHS.grHodge 0).obj (P C)) : y = 0 := by
  let U : Submodule ℂ C.complexSpace := (P C).hodge.F 0
  let D : Submodule ℂ C.complexSpace := (P C).hodge.F 1
  let z : U ⧸ D.comap U.subtype := y
  change z = 0
  exact subquotient_eq_zero (show U ≤ D from le_rfl) z

-- At the weight jump, `W₂` is the whole space and `W₁` is zero.
example (x : V) (hx : x ≠ 0) : ∃ y : (RationalMHS.grWeight 2).obj (P C), y ≠ 0 := by
  let U : Submodule ℚ V := (P C).hodge.W 2
  let D : Submodule ℚ V := (P C).hodge.W 1
  change ∃ y : U ⧸ D.comap U.subtype, y ≠ 0
  exact subquotient_has_nonzero rfl rfl x hx

-- Above the jump, `W₃` and `W₂` coincide.
example (y : (RationalMHS.grWeight 3).obj (P C)) : y = 0 := by
  let U : Submodule ℚ V := (P C).hodge.W 3
  let D : Submodule ℚ V := (P C).hodge.W 2
  let z : U ⧸ D.comap U.subtype := y
  change z = 0
  exact subquotient_eq_zero (show U ≤ D from le_rfl) z

-- The bidegree `(p,m)=(1,2)` contains the `(1,1)` component.
-- Reversing `p` and `m`, or taking `Wₘ` instead of `Wₘ₋₁` in the denominator, kills it.
example (x : C.complexSpace) (hx : x ≠ 0) :
    ∃ y : (RationalMHS.grHodgeWeight 1 2).obj (P C), y ≠ 0 := by
  let U : Submodule ℂ C.complexSpace := (P C).weightComplex 2 ⊓ (P C).hodge.F 1
  let D : Submodule ℂ C.complexSpace := ((P C).weightComplex 1 ⊓ (P C).hodge.F 1) ⊔
    ((P C).weightComplex 2 ⊓ (P C).hodge.F 2)
  change ∃ y : U ⧸ D.comap U.subtype, y ≠ 0
  have h₁ : (P C).weightComplex 1 = ⊥ := complexified_bot C
  have h₂ : (P C).weightComplex 2 = ⊤ := complexified_top C
  have hF₁ : (P C).hodge.F 1 = ⊤ := rfl
  have hF₂ : (P C).hodge.F 2 = ⊥ := rfl
  have hxW : x ∈ (P C).weightComplex 2 ⊓ (P C).hodge.F 1 := by
    rw [h₂, hF₁, inf_idem]
    exact (show x ∈ (⊤ : Submodule ℂ C.complexSpace) from Submodule.mem_top)
  refine ⟨Submodule.Quotient.mk ⟨x, hxW⟩, fun h ↦ hx ?_⟩
  have hm₀ := (Submodule.Quotient.mk_eq_zero (D.comap U.subtype)).mp h
  have hm : x ∈ D := hm₀
  have hD : D ≤ (⊥ : Submodule ℂ C.complexSpace) := by
    exact sup_le (inf_le_left.trans_eq h₁) (inf_le_right.trans_eq hF₂)
  exact (Submodule.mem_bot ℂ).mp (hD hm)

-- The swapped bidegree is genuinely zero on this same object.
example (y : (RationalMHS.grHodgeWeight 2 1).obj (P C)) : y = 0 := by
  let U : Submodule ℂ C.complexSpace := (P C).weightComplex 1 ⊓ (P C).hodge.F 2
  let D : Submodule ℂ C.complexSpace := ((P C).weightComplex (1 - 1) ⊓ (P C).hodge.F 2) ⊔
    ((P C).weightComplex 1 ⊓ (P C).hodge.F (2 + 1))
  let hy : U ⧸ D.comap U.subtype := y
  change hy = 0
  obtain ⟨v, hvy⟩ := Submodule.Quotient.mk_surjective (D.comap U.subtype) hy
  rw [← hvy]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  have hv : v.val = (0 : C.complexSpace) := by
    have hmem : v.val ∈ (P C).weightComplex 1 := v.property.1
    have hW : (P C).weightComplex 1 = ⊥ := complexified_bot C
    exact (Submodule.mem_bot ℂ).mp (hW ▸ hmem)
  have hv' : v = (0 : U) := Subtype.ext hv
  rw [hv']
  exact Submodule.zero_mem _

end MathlibExtTest.Geometry.MixedHodgeCategory
