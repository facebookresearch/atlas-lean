/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.ModularForms.TraceGamma0Cosets

/-! Tests for `MathlibExt.NumberTheory.ModularForms.TraceGamma0Cosets`. -/

open CongruenceSubgroup ModularForm Matrix
open scoped MatrixGroups

namespace MathlibExtTest.TraceGamma0Cosets

-- The trace over explicit right-coset representatives.
example {𝒢 ℋ : Subgroup (GL (Fin 2) ℝ)} [𝒢.IsFiniteRelIndex ℋ] {k : ℤ}
    (s : Fin 3 → GL (Fin 2) ℝ) (hs : ∀ i, s i ∈ ℋ) (hinj : ∀ i j, s i * (s j)⁻¹ ∈ 𝒢 → i = j)
    (hsurj : ∀ h ∈ ℋ, ∃ i, s i * h ∈ 𝒢) (f : CuspForm 𝒢 k) :
    ⇑(CuspForm.trace ℋ f) = ∑ i, ⇑f ∣[k] s i :=
  CuspForm.coe_trace_eq_sum_slash s hs hinj hsurj f

-- The same for a slash-invariant form.
example {𝒢 ℋ : Subgroup (GL (Fin 2) ℝ)} [𝒢.IsFiniteRelIndex ℋ] {k : ℤ}
    (s : Fin 3 → GL (Fin 2) ℝ) (hs : ∀ i, s i ∈ ℋ) (hinj : ∀ i j, s i * (s j)⁻¹ ∈ 𝒢 → i = j)
    (hsurj : ∀ h ∈ ℋ, ∃ i, s i * h ∈ 𝒢) (f : SlashInvariantForm 𝒢 k) :
    ⇑(SlashInvariantForm.trace ℋ f) = ∑ i, ⇑f ∣[k] s i :=
  SlashInvariantForm.coe_trace_eq_sum_slash s hs hinj hsurj f

-- It applies to Mathlib's trace of a modular form, `ModularForm.trace`.
example {𝒢 ℋ : Subgroup (GL (Fin 2) ℝ)} [𝒢.IsFiniteRelIndex ℋ] {k : ℤ}
    (s : Fin 3 → GL (Fin 2) ℝ) (hs : ∀ i, s i ∈ ℋ) (hinj : ∀ i j, s i * (s j)⁻¹ ∈ 𝒢 → i = j)
    (hsurj : ∀ h ∈ ℋ, ∃ i, s i * h ∈ 𝒢) (f : ModularForm 𝒢 k) :
    ⇑(ModularForm.trace ℋ f) = ∑ i, ⇑f ∣[k] s i := by
  rw [ModularForm.coe_trace, ← SlashInvariantForm.coe_trace ℋ f]
  exact SlashInvariantForm.coe_trace_eq_sum_slash s hs hinj hsurj f

-- `p ∣ M`: the `p` lower unipotent representatives.
example {p M N : ℕ} [NeZero N] [NeZero M] (hp : p.Prime) (hNM : N = p * M) (hpM : p ∣ M)
    (g : CuspForm (Gamma0 N) 2) :
    ⇑(CuspForm.trace (Subgroup.map (SpecialLinearGroup.mapGL ℝ) (Gamma0 M)) g) =
      ∑ j : Fin p, ⇑g ∣[(2 : ℤ)] SpecialLinearGroup.mapGL ℝ
        (⟨!![1, 0; -((M : ℤ) * (j : ℕ)), 1], by simp [det_fin_two_of]⟩ : SL(2, ℤ)) :=
  CuspForm.coe_trace_Gamma0_of_dvd_div hp hNM hpM g

-- `p ∤ M`: one more representative from an Atkin–Lehner datum.
example {p N : ℕ} [NeZero N] (hp : p.Prime) (W : AtkinLehnerDatum N p) [NeZero W.R]
    (g : CuspForm (Gamma0 N) 2) :
    ⇑(CuspForm.trace (Subgroup.map (SpecialLinearGroup.mapGL ℝ) (Gamma0 W.R)) g) =
      ∑ j : Fin p, ⇑g ∣[(2 : ℤ)] SpecialLinearGroup.mapGL ℝ
          (⟨!![1, 0; -((W.R : ℤ) * (j : ℕ)), 1], by simp [det_fin_two_of]⟩ : SL(2, ℤ)) +
        ⇑g ∣[(2 : ℤ)] SpecialLinearGroup.mapGL ℝ (⟨!![W.a, W.b; (W.R : ℤ), (p : ℤ)], by
          rw [det_fin_two_of]; linear_combination W.bezout⟩ : SL(2, ℤ)) :=
  CuspForm.coe_trace_Gamma0_of_atkinLehnerDatum hp W g

end MathlibExtTest.TraceGamma0Cosets
