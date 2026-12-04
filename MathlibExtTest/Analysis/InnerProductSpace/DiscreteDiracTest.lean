/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.DiscreteDirac

/-! Tests of the discrete Dirac operator and its enclosure. -/

noncomputable section

private abbrev Fibre := EuclideanSpace ℂ (Fin 2)
private abbrev Sequence := lp (fun _ : ℤ ↦ Fibre) 2

-- Cancels the two on-site off-diagonal terms at the sites supporting the eigenvector.
private def cancelOnsite : Fibre →L[ℂ] Fibre :=
  -((EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 0 1) +
    (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 1 1))

private def potential (n : ℤ) : Fibre →L[ℂ] Fibre :=
  if n = 0 ∨ n = -1 then cancelOnsite else 0

private theorem potential_summable : Summable (fun n : ℤ ↦ ‖potential n‖) := by
  have h₀ := (hasSum_ite_eq (0 : ℤ) ‖cancelOnsite‖).summable
  have h₁ := (hasSum_ite_eq (-1 : ℤ) ‖cancelOnsite‖).summable
  convert h₀.add h₁ using 1
  funext n
  by_cases h0 : n = 0
  · subst n
    simp [potential]
  by_cases h1 : n = -1
  · subst n
    simp [potential]
  simp [potential, h0, h1]

private theorem potential_bounded (n : ℤ) : ‖potential n‖ ≤ ‖cancelOnsite‖ := by
  unfold potential
  split <;> simp

private def vector : Sequence :=
  lp.single (E := fun _ : ℤ ↦ Fibre) 2 0 (EuclideanSpace.single 0 1) +
    lp.single (E := fun _ : ℤ ↦ Fibre) 2 (-1) (EuclideanSpace.single 1 1)

private theorem vector_apply_zero (n : ℤ) : vector n 0 = if n = 0 then 1 else 0 := by
  by_cases h0 : n = 0 <;> by_cases h1 : n = -1 <;>
    simp [vector, lp.single_apply, h0, h1]

private theorem vector_apply_one (n : ℤ) : vector n 1 = if n = -1 then 1 else 0 := by
  by_cases h0 : n = 0 <;> by_cases h1 : n = -1 <;>
    simp [vector, lp.single_apply, h0, h1]

-- A nonzero vector supported at sites 0 and -1 is an eigenvector with eigenvalue -1.
private theorem eigenvalue_neg_one :
    Module.End.HasEigenvalue (lp.discreteDirac 0 potential potential_bounded).toLinearMap (-1) := by
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := vector) ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff]
    apply lp.ext
    funext n
    ext i
    have hleft : n - 1 = -1 ↔ n = 0 := by omega
    have hright : n + 1 = 0 ↔ n = -1 := by omega
    fin_cases i
    · change lp.discreteDirac 0 potential potential_bounded vector n 0 = ((-1 : ℂ) • vector) n 0
      rw [lp.discreteDirac_apply_zero]
      by_cases h0 : n = 0 <;> by_cases h1 : n = -1 <;>
        simp [potential, cancelOnsite, vector_apply_zero, vector_apply_one,
          hleft, h0, h1]
    · change lp.discreteDirac 0 potential potential_bounded vector n 1 = ((-1 : ℂ) • vector) n 1
      rw [lp.discreteDirac_apply_one]
      by_cases h0 : n = 0 <;> by_cases h1 : n = -1 <;>
        simp [potential, cancelOnsite, vector_apply_zero, vector_apply_one,
          hright, h0, h1]
  · intro h
    have hz := congrArg (fun ψ : Sequence ↦ ψ 0 0) h
    simp [vector_apply_zero] at hz

-- At zero potential and zero mass, an impulse at site `0` spreads only to the
-- neighbouring sites with the signs from the two coordinate formulas.
private def zeroImpulse : Sequence :=
  lp.single (E := fun _ : ℤ ↦ Fibre) 2 0 (EuclideanSpace.single 0 1)

private theorem zeroImpulse_apply_zero (n : ℤ) :
    zeroImpulse n 0 = if n = 0 then 1 else 0 := by
  by_cases h0 : n = 0 <;> simp [zeroImpulse, lp.single_apply, h0]

private theorem zeroImpulse_apply_one (n : ℤ) : zeroImpulse n 1 = 0 := by
  by_cases h0 : n = 0 <;> simp [zeroImpulse, lp.single_apply, Pi.single_apply, PiLp.single_apply, h0]

private theorem zeroImpulse_ne_zero : zeroImpulse ≠ 0 := by
  intro h
  have hz := congrArg (fun ψ : Sequence ↦ ψ 0 0) h
  simp [zeroImpulse_apply_zero] at hz

private theorem zeroPotential_bound :
    ∀ n : ℤ, ‖(0 : Fibre →L[ℂ] Fibre)‖ ≤ (0 : ℝ) := fun n => by simp

private theorem discreteDirac_zero_impulse :
    lp.discreteDirac 0 (fun _ : ℤ ↦ (0 : Fibre →L[ℂ] Fibre)) zeroPotential_bound zeroImpulse 0 1 = 1 ∧
      lp.discreteDirac 0 (fun _ : ℤ ↦ (0 : Fibre →L[ℂ] Fibre)) zeroPotential_bound zeroImpulse (-1) 1
        = -1 := by
  constructor
  · rw [lp.discreteDirac_apply_one]
    simp [zeroImpulse_apply_zero, zeroImpulse_apply_one]
  · rw [lp.discreteDirac_apply_one]
    simp [zeroImpulse_apply_zero, zeroImpulse_apply_one]

-- Use the enclosure at an actual eigenvalue with mass at the allowed endpoint.
example : (3 : ℝ) ≤ 4 * (∑' n : ℤ, ‖potential n‖) ^ 2 := by
  have h := lp.discreteDirac_eigenvalue_bound_of_hasEigenvalue
    0 le_rfl potential potential_summable potential_bounded eigenvalue_neg_one
  norm_num [Complex.norm_ofNat] at h ⊢
  exact h

-- Transfer the same eigenvalue to the coordinatewise spectrum before applying the copied theorem.
example :
    ‖(-1 : ℂ) ^ 2 - (0 : ℂ) ^ 2‖ * ‖(-1 : ℂ) ^ 2 - (0 : ℂ) ^ 2 - 4‖ ≤
      (‖(-1 : ℂ) + 0‖ + ‖(-1 : ℂ) - 0‖) ^ 2 * (∑' n : ℤ, ‖potential n‖) ^ 2 := by
  have hz : (-1 : ℂ) ∈ lp.discreteDiracPointSpectrum 0 potential := by
    rw [lp.discreteDiracPointSpectrum_eq 0 potential potential_bounded]
    exact eigenvalue_neg_one
  exact lp.discreteDirac_eigenvalue_bound_of_mem_pointSpectrum 0 le_rfl potential potential_summable hz

-- The same eigenvalue is ruled out for the free operator at mass zero.
example :
    ¬ Module.End.HasEigenvalue
      (lp.discreteDirac 0 (fun _ : ℤ ↦ 0) (C := 0) (by simp)).toLinearMap (-1) := by
  intro hz
  have h := lp.discreteDirac_eigenvalue_bound_of_hasEigenvalue
    0 le_rfl (fun _ ↦ 0) (by simp) (by simp) hz
  norm_num [Complex.norm_ofNat] at h
