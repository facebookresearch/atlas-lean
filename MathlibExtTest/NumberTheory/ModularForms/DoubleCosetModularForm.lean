/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.DoubleCosetModularForm

/-! Tests for `MathlibExt.NumberTheory.ModularForms.DoubleCosetModularForm`. -/

open Matrix Pointwise ModularForm

namespace DoubleCosetModularFormTest

#check @ModularForm.coe_doubleCosetMap_eq_sum
#check @ModularForm.sum_quotientFunc_translate_eq_sum

-- A decomposition of `Γ α Γ` into disjoint right cosets `Γ a`, in the form that
-- `ModularForm.coe_doubleCosetMap_eq_sum` takes, from
-- `Subgroup.IsArithmetic.exists_finset_mul_singleton_mul_eq_iUnion`.
theorem exists_decomposition (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic]
    (α : GL (Fin 2) ℚ) :
    ∃ t : Finset (GL (Fin 2) ℝ),
      (Γ : Set (GL (Fin 2) ℝ)) * {GeneralLinearGroup.map (Rat.castHom ℝ) α} *
          (Γ : Set (GL (Fin 2) ℝ)) = ⋃ a ∈ t, (Γ : Set (GL (Fin 2) ℝ)) * {a} ∧
      ∀ a ∈ t, ∀ a' ∈ t,
        (((Γ : Set (GL (Fin 2) ℝ)) * {a}) ∩ ((Γ : Set (GL (Fin 2) ℝ)) * {a'})).Nonempty →
          a = a' := by
  classical
  obtain ⟨s, -, heq, hdisj⟩ := Subgroup.IsArithmetic.exists_finset_mul_singleton_mul_eq_iUnion Γ α
  refine ⟨s.image (GeneralLinearGroup.map (Rat.castHom ℝ) α * ·), ?_, ?_⟩
  · rw [heq, Finset.set_biUnion_finset_image]
  · simp only [Finset.mem_image]
    rintro _ ⟨β, hβ, rfl⟩ _ ⟨β', hβ', rfl⟩ hne
    rw [hdisj β hβ β' hβ' hne]

-- The double coset of `α = 1` is the single right coset `Γ = Γ * {1}`.
theorem doubleCoset_one (Γ : Subgroup (GL (Fin 2) ℝ)) :
    (Γ : Set (GL (Fin 2) ℝ)) * {GeneralLinearGroup.map (Rat.castHom ℝ) 1} *
      (Γ : Set (GL (Fin 2) ℝ)) = ⋃ a ∈ ({1} : Finset (GL (Fin 2) ℝ)),
        (Γ : Set (GL (Fin 2) ℝ)) * {a} := by
  simp [coe_mul_coe]

-- For `α = 1` the operator is the identity.
example (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic] (k : ℤ) (f : ModularForm Γ k) :
    ModularForm.doubleCosetMap Γ 1 f = f := by
  ext τ
  rw [ModularForm.coe_doubleCosetMap_eq_sum Γ 1 f (doubleCoset_one Γ) (by simp)]
  simp

-- The same at the concrete level `Γ₀(5)`, as a subgroup of `GL₂(ℝ)`, in weight `4`: the
-- arithmeticity instance is found for a congruence subgroup.
example (f : ModularForm (CongruenceSubgroup.Gamma0 5 : Subgroup (GL (Fin 2) ℝ)) 4) :
    ModularForm.doubleCosetMap _ 1 f = f := by
  ext τ
  rw [ModularForm.coe_doubleCosetMap_eq_sum _ 1 f (doubleCoset_one _) (by simp)]
  simp

-- The operator sends the zero form to zero, for every `α`.
example (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic] (k : ℤ) (α : GL (Fin 2) ℚ) :
    ModularForm.doubleCosetMap Γ α (0 : ModularForm Γ k) = 0 := by
  obtain ⟨t, ht, hdisj⟩ := exists_decomposition Γ α
  ext τ
  rw [ModularForm.coe_doubleCosetMap_eq_sum Γ α 0 ht hdisj]
  simp

-- The operator is additive, for every `α`, computed through a right coset decomposition.
example (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic] (k : ℤ) (α : GL (Fin 2) ℚ)
    (f g : ModularForm Γ k) :
    ModularForm.doubleCosetMap Γ α (f + g) =
      ModularForm.doubleCosetMap Γ α f + ModularForm.doubleCosetMap Γ α g := by
  obtain ⟨t, ht, hdisj⟩ := exists_decomposition Γ α
  ext τ
  simp only [FunLike.coe_add, Pi.add_apply, ModularForm.coe_doubleCosetMap_eq_sum Γ α _ ht hdisj,
    Finset.sum_apply, SlashAction.add_slash, ← Finset.sum_add_distrib]

end DoubleCosetModularFormTest
