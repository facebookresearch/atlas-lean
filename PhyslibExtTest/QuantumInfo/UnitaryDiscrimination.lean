/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.UnitaryDiscrimination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

noncomputable section

open Matrix Complex UnitaryDiscrimination
open scoped Matrix

namespace UnitaryDiscriminationExamples

private abbrev Q := Fin 2
private def gate (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : Matrix.unitaryGroup Q ℂ :=
  ⟨Matrix.diagonal ![(a : ℂ) + b*I, (a : ℂ) - b*I], by
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.diagonal_apply,
        Complex.mul_re, Complex.mul_im] <;> nlinarith⟩

private def plusKet : Ket Q := ⟨fun _ ↦ (1+I)/2, by
  simp only [Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq]
  norm_num [Complex.normSq_apply]⟩

-- The spectral chord from a+bi to a−bi has least modulus |a|. Its midpoint is reached by
-- an equal-amplitude superposition, whereas even varying the phase of the input cannot
-- change the real part of the overlap.
private lemma chord (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : spectralDistance 1 (gate a b h) = |a| := by
  let z (ψ : Ket Q) := star (ψ : Q → ℂ) ⬝ᵥ ((gate a b h).val *ᵥ (ψ : Q → ℂ))
  have re_z (ψ : Ket Q) : (z ψ).re = a := by
    have hn := ψ.normalized
    simp only [Fin.sum_univ_two, Complex.normSq_apply] at hn
    simp [z, gate, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two,
      Complex.mul_re, Complex.mul_im]
    linear_combination a * hn
  have mid : z plusKet = (a : ℂ) := by
    apply Complex.ext <;>
      simp [z, gate, plusKet, Ket.apply, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two,
        map_ofNat, Complex.mul_re, Complex.mul_im] <;> ring
  have opt := minimum_overlap (1 : Matrix.unitaryGroup Q ℂ) (gate a b h)
  change IsLeast (Set.range fun ψ : Ket Q ↦ ‖star (ψ : Q → ℂ) ⬝ᵥ
    (((1 : Matrix Q Q ℂ)ᴴ * (gate a b h).val) *ᵥ (ψ : Q → ℂ))‖) _ at opt
  rw [Matrix.conjTranspose_one, one_mul] at opt
  change IsLeast (Set.range fun ψ : Ket Q ↦ ‖z ψ‖) _ at opt
  refine le_antisymm ?_ ?_
  · have hu := opt.2 (Set.mem_range_self plusKet)
    change _ ≤ ‖z plusKet‖ at hu; simpa only [mid, Complex.norm_real, Real.norm_eq_abs] using hu
  · obtain ⟨ψ,hψ⟩ := opt.1; change ‖z ψ‖ = _ at hψ
    rw [← hψ, ← re_z ψ]; exact Complex.abs_re_le_norm _

-- A non-real pair of eigenvalues gives a strictly intermediate optimum: 9/10 even with a
-- qutrit reference and an arbitrary joint binary POVM; a system-only pure input reaches it.
example :
    let U := (1 : Matrix.unitaryGroup Q ℂ)
    let V := gate (3/5) (4/5) (by norm_num)
    IsGreatest {s : ℝ | ∃ ρ : MState (Q × Fin 3), ∃ B : POVM Bool (Q × Fin 3),
      equalPriorSuccess (((CPTPMap.ofUnitary U).prod (CPTPMap.id (dIn := Fin 3))) ρ)
        (((CPTPMap.ofUnitary V).prod (CPTPMap.id (dIn := Fin 3))) ρ) B = s} (9/10) ∧
    ∃ ψ : Ket Q, ∃ B : POVM Bool Q, equalPriorSuccess (CPTPMap.ofUnitary U (MState.pure ψ))
      (CPTPMap.ofUnitary V (MState.pure ψ)) B = 9/10 := by
  intro U V
  have opt := optimal_success (k := Fin 3) U V
  have hd : spectralDistance U V = 3/5 := by rw [chord]; norm_num
  have hp : (1 + Real.sqrt (1 - spectralDistance U V ^ 2)) / 2 = 9/10 := by
    rw [hd, show 1 - (3/5 : ℝ)^2 = (4/5 : ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨hp ▸ opt.1, ?_⟩
  obtain ⟨ψ,B,_,hB⟩ := opt.2.1; exact ⟨ψ,B,hB.trans hp⟩

-- Antipodal eigenvalues allow perfect discrimination. A scalar global sign, in contrast,
-- does not distinguish two channels at all.
example :
    ∃ ψ : Ket Q, ∃ B : POVM Bool Q, equalPriorSuccess
      (CPTPMap.ofUnitary (1 : Matrix.unitaryGroup Q ℂ) (MState.pure ψ))
      (CPTPMap.ofUnitary (gate 0 1 (by norm_num)) (MState.pure ψ)) B = 1 := by
  obtain ⟨ψ, B, _, h⟩ := (optimal_success (k := Fin 1) 1 (gate 0 1 (by norm_num))).2.1
  refine ⟨ψ, B, h.trans ?_⟩
  rw [chord]; norm_num

example : (1 + Real.sqrt (1 - spectralDistance 1 (gate (-1) 0 (by norm_num)) ^ 2)) / 2 = 1/2 := by
  rw [chord]; norm_num

end UnitaryDiscriminationExamples
