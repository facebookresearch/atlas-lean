/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.KummerCorrespondence

/-! # Boundary and character tests for finite Kummer theory -/

open IntermediateField

variable {F : Type*} [Field F]

-- Exponent one: the one admissible subgroup generates precisely the base field.
example : adjoin F {x : AlgebraicClosure F | ∃ b : (⊤ : Subgroup Fˣ),
    x ^ 1 = algebraMap F _ ((b.1 : Fˣ) : F)} = ⊥ := by
  apply le_antisymm _ bot_le
  apply adjoin_le_iff.mpr
  rintro x ⟨b, hb⟩
  rw [pow_one] at hb
  exact hb ▸ (⊥ : IntermediateField F (AlgebraicClosure F)).algebraMap_mem _

-- A subgroup of square classes of order four gives a biquadratic extension, not a cyclic one.
example {ζ : F} (hζ : IsPrimitiveRoot ζ 2) (B : Subgroup Fˣ)
    (hB : (powMonoidHom 2).range ≤ B) [Finite (B ⧸ (powMonoidHom 2).range.subgroupOf B)]
    (hcard : (powMonoidHom 2).range.relIndex B = 4) :
    Module.finrank F (adjoin F {x : AlgebraicClosure F | ∃ b : B,
      x ^ 2 = algebraMap F _ ((b.1 : Fˣ) : F)}) = 4 := by
  obtain ⟨e, hforward, hinverse, hdegree⟩ := kummerCorrespondence (by decide : 0 < 2) hζ
  let b := (⟨B, hB, inferInstance⟩ : {B : Subgroup Fˣ // (powMonoidHom 2).range ≤ B ∧
    Finite (B ⧸ (powMonoidHom 2).range.subgroupOf B)})
  have he := (hdegree (e.symm b)).1
  rw [← hforward, e.apply_symm_apply] at he
  rw [← hinverse b]
  exact he.trans hcard

-- If an automorphism negates a square root, its character has value -1 at that automorphism.
example {ζ : F} (hζ : IsPrimitiveRoot ζ 2) (E : IntermediateField F (AlgebraicClosure F))
    [FiniteDimensional F E] [IsGalois F E] [IsMulCommutative (Gal(E/F))]
    (he : Monoid.exponent Gal(E/F) ∣ 2) (a : Fˣ) (α : Eˣ)
    (ha : α ^ 2 = Units.map (algebraMap F E) a) (σ : Gal(E/F)) (hσ : σ (α : E) = -α) :
    ∃ χ : Gal(E/F) →* rootsOfUnity 2 F, algebraMap F E ((χ σ).1 : F) = -1 := by
  obtain ⟨_, _, _, h⟩ := kummerCorrespondence (by decide : 0 < 2) hζ
  obtain ⟨_, χ, hχ⟩ := h ⟨E, inferInstance, inferInstance, inferInstance, he⟩
  let b : (powMonoidHom 2 : Eˣ →* Eˣ).range.comap (Units.map (algebraMap F E)) := by
    refine ⟨a, ?_⟩
    change ∃ u : Eˣ, u ^ 2 = Units.map (algebraMap F E) a
    exact ⟨α, ha⟩
  refine ⟨χ (QuotientGroup.mk b), (hχ b α ha σ).trans ?_⟩
  rw [hσ, neg_div, div_self α.ne_zero]
