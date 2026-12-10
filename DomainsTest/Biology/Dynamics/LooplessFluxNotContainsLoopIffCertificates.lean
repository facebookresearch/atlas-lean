/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.LooplessFluxNotContainsLoopIffCertificates
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for loopless flux certificates

The one-metabolite two-reaction network `A = [1, -1]` with kernel-spanning row `N = [1, 1]`
exercises the loop alternative: the steady-state flux `(1, 1)` contains a loop and admits no
certificate of either form, while the opposite-direction flux `(1, -1)` and the flux `(1, 0)`
with an inactive reaction admit both a metabolite-potential and a reaction-energy certificate,
with explicit witnesses in each case.

Source: E. Noor, N. E. Lewis, R. Milo, "A proof for loop-law constraints in stoichiometric
metabolic networks", BMC Systems Biology 6 (2012), 140, Corollaries 2–3 and equations (1)–(2),
https://doi.org/10.1186/1752-0509-6-140.
-/

namespace DomainsTest.Biology.LooplessFluxNotContainsLoopIffCertificates

open WantedExt.Biology.LooplessFluxWanted
open scoped Matrix

private def A : Matrix (Fin 1) (Fin 2) ℝ := !![1, -1]

private def N : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]

private def vloop : Fin 2 → ℝ := fun _ => 1

private def vopp : Fin 2 → ℝ := ![1, -1]

private def vinact : Fin 2 → ℝ := ![1, 0]

private theorem hsign_neg1 : Real.sign (-1 : ℝ) = -1 :=
  Real.sign_of_neg (neg_lt_zero.mpr one_pos)

private theorem hA : ∀ x : Fin 2 → ℝ, A *ᵥ x = 0 ↔ x 0 = x 1 := by
  intro x
  have h0 : (A *ᵥ x) 0 = x 0 - x 1 := by
    rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
    simp [A]
    ring
  constructor
  · intro h
    have h' := congrFun h 0
    rw [h0] at h'
    simp only [Pi.zero_apply] at h'
    exact sub_eq_zero.mp h'
  · intro h
    ext k
    fin_cases k
    simp [h0, h]

private theorem hNmem :
    ∀ x : Fin 2 → ℝ, x ∈ Submodule.span ℝ (Set.range N) ↔ x 0 = x 1 := by
  intro x
  constructor
  · intro hx
    refine Submodule.span_induction (p := fun z _ => z 0 = z 1) ?mem ?zero ?add ?smul hx
    · intro z hz
      obtain ⟨j, rfl⟩ := hz
      fin_cases j
      simp [N]
    · simp
    · intro z1 z2 _ _ ih1 ih2
      simp [Pi.add_apply, ih1, ih2]
    · intro a z _ ih
      simp [Pi.smul_apply, smul_eq_mul, ih]
  · intro h
    have hx : x = (x 0) • N 0 := by
      ext i
      fin_cases i
      · simp [N, Pi.smul_apply, smul_eq_mul]
      · simp [N, Pi.smul_apply, smul_eq_mul, h]
    rw [hx]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)

private theorem hN' : Submodule.span ℝ (Set.range N) = LinearMap.ker A.mulVecLin := by
  ext x
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  rw [hNmem x, hA x]

private theorem loop_present : ContainsLoop A vloop := by
  refine ⟨fun _ => (1 : ℝ), ?_, ?_, fun i => Or.inl rfl⟩
  · intro h
    have h0 := congrFun h 0
    simp at h0
  · ext k
    fin_cases k
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem no_pot_of_loop :
    ¬∃ y : Fin 1 → ℝ, ∀ i, vloop i ≠ 0 → Real.sign ((Aᵀ *ᵥ y) i) = -Real.sign (vloop i) := by
  have hY := (not_containsLoop_iff_certificates A vloop N hN').1
  exact fun hcert => hY.mpr hcert loop_present

private theorem no_energy_of_loop :
    ¬∃ G : Fin 2 → ℝ, N *ᵥ G = 0 ∧
      ∀ i, vloop i ≠ 0 → Real.sign (G i) = -Real.sign (vloop i) := by
  have hG := (not_containsLoop_iff_certificates A vloop N hN').2
  exact fun hcert => hG.mpr hcert loop_present

private theorem no_loop_opp : ¬ContainsLoop A vopp := by
  rintro ⟨x, hx0, hAx, hsign⟩
  have heq : x 0 = x 1 := (hA x).mp hAx
  have hs0 := hsign 0
  have hs1 := hsign 1
  have hv0 : vopp 0 = 1 := by simp [vopp]
  have hv1 : vopp 1 = -1 := by simp [vopp]
  rw [hv0, Real.sign_one] at hs0
  rw [hv1, hsign_neg1] at hs1
  rw [heq] at hs0
  rcases hs0 with hs0 | hs0
  · rcases hs1 with hs1 | hs1
    · rw [hs0] at hs1
      norm_num at hs1
    · rw [hs1] at hs0
      norm_num at hs0
  · rcases hs1 with hs1 | hs1
    · rw [hs0] at hs1
      norm_num at hs1
    · have hx1 : x 1 = 0 := Real.sign_eq_zero_iff.mp hs1
      have hx0' : x 0 = 0 := heq.trans hx1
      apply hx0
      ext i
      fin_cases i
      · exact hx0'
      · exact hx1

private theorem certs_opp :
    (∃ y : Fin 1 → ℝ, ∀ i, vopp i ≠ 0 → Real.sign ((Aᵀ *ᵥ y) i) = -Real.sign (vopp i)) ∧
    (∃ G : Fin 2 → ℝ, N *ᵥ G = 0 ∧
      ∀ i, vopp i ≠ 0 → Real.sign (G i) = -Real.sign (vopp i)) :=
  ⟨(not_containsLoop_iff_certificates A vopp N hN').1.mp no_loop_opp,
    (not_containsLoop_iff_certificates A vopp N hN').2.mp no_loop_opp⟩

private theorem explicit_pot : ∀ i, vopp i ≠ 0 →
    Real.sign ((Aᵀ *ᵥ (fun _ : Fin 1 => (-1 : ℝ))) i) = -Real.sign (vopp i) := by
  intro i _
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, A, vopp, Real.sign_one,
      hsign_neg1]
  · simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, A, vopp, Real.sign_one,
      hsign_neg1]

private theorem explicit_energy : N *ᵥ ![-1, 1] = 0 ∧
    ∀ i, vopp i ≠ 0 → Real.sign ((![-1, 1] : Fin 2 → ℝ) i) = -Real.sign (vopp i) := by
  refine ⟨?_, fun i _ => ?_⟩
  · ext k
    fin_cases k
    simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · fin_cases i
    · simp [vopp, Real.sign_one, hsign_neg1]
    · simp [vopp, Real.sign_one, hsign_neg1]

private theorem no_loop_inactive : ¬ContainsLoop A vinact := by
  rintro ⟨x, hx0, hAx, hsign⟩
  have heq : x 0 = x 1 := (hA x).mp hAx
  have hs1 := hsign 1
  have hv1 : vinact 1 = 0 := by simp [vinact]
  rw [hv1, Real.sign_zero] at hs1
  have hx1 : x 1 = 0 := by
    rcases hs1 with h | h <;> exact Real.sign_eq_zero_iff.mp h
  have hx0' : x 0 = 0 := heq.trans hx1
  apply hx0
  ext i
  fin_cases i
  · exact hx0'
  · exact hx1

private theorem certs_inactive :
    (∃ y : Fin 1 → ℝ, ∀ i, vinact i ≠ 0 → Real.sign ((Aᵀ *ᵥ y) i) = -Real.sign (vinact i)) ∧
    (∃ G : Fin 2 → ℝ, N *ᵥ G = 0 ∧
      ∀ i, vinact i ≠ 0 → Real.sign (G i) = -Real.sign (vinact i)) :=
  ⟨(not_containsLoop_iff_certificates A vinact N hN').1.mp no_loop_inactive,
    (not_containsLoop_iff_certificates A vinact N hN').2.mp no_loop_inactive⟩

private theorem explicit_pot_inactive : ∀ i, vinact i ≠ 0 →
    Real.sign ((Aᵀ *ᵥ (fun _ : Fin 1 => (-1 : ℝ))) i) = -Real.sign (vinact i) := by
  intro i hi
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, A, vinact, Real.sign_one,
      hsign_neg1]
  · exfalso
    apply hi
    simp [vinact]

private theorem explicit_energy_inactive : N *ᵥ ![-1, 1] = 0 ∧
    ∀ i, vinact i ≠ 0 → Real.sign ((![-1, 1] : Fin 2 → ℝ) i) = -Real.sign (vinact i) := by
  refine ⟨?_, fun i hi => ?_⟩
  · ext k
    fin_cases k
    simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · fin_cases i
    · simp [vinact, Real.sign_one, hsign_neg1]
    · exfalso
      apply hi
      simp [vinact]

end DomainsTest.Biology.LooplessFluxNotContainsLoopIffCertificates
