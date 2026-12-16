/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.AnisotropicParallelLines
import Mathlib.Tactic.NormNum

/-!
# Tests for parallel-line steady states of the anisotropic interaction model

Finite-range indicator coefficients with `χ = 1/2` on two configurations: the
two-line `lineConfig 2 3`, where every cross-line displacement wraps to `-1/2`
so the forces vanish through the finite-range hypotheses, and the three-line
`lineConfig 3 2`, where cross-line pairs interact with nonzero force. Both the
Kücken–Champod and directional steady states are instantiated on each
configuration; the wrapped `lineConfig 3 2` displacements and the cancellation
of a nonzero Kücken–Champod summand by its mirror are checked directly.

Source: B. Düring, C. Gottschlich, S. Huckemann, L. M. Kreusser and C.-B. Schönlieb, "An Anisotropic
Interaction Model for Simulating Fingerprints", arXiv:1711.07417 (2017), Section 1 (particle model
and forces), Section 2 (force coefficients, general setting), Section 3.1 (Proposition 3.1),
https://doi.org/10.48550/arXiv.1711.07417.
-/

namespace DomainsTest.Biology.AnisotropicParallelLines

open WantedExt.Biology.AnisotropicParallelLinesWanted

private noncomputable def fR : ℝ → ℝ := fun ρ => if ρ < 1 / 2 then 2 else 0

private noncomputable def fA : ℝ → ℝ := fun ρ => if ρ < 1 / 2 then 1 else 0

private noncomputable def fs : ℝ → ℝ := fun ρ => if ρ < 1 / 2 then 3 else 0

private noncomputable def fl : ℝ → ℝ := fun ρ => if ρ < 1 / 2 then 4 else 0

private theorem hKC : ∀ d : EuclideanSpace ℝ (Fin 2), 1 / 2 ≤ ‖d‖ →
    kuckenChampodForce fR fA (1 / 2) d = 0 := by
  intro d hd
  have hneg : ¬‖d‖ < 1 / 2 := not_lt.mpr hd
  simp only [kuckenChampodForce, fR, fA, hneg, ite_false, zero_smul, add_zero]

private theorem hDir : ∀ d : EuclideanSpace ℝ (Fin 2), 1 / 2 ≤ ‖d‖ →
    directionalForce fs fl d = 0 := by
  intro d hd
  have hneg : ¬‖d‖ < 1 / 2 := not_lt.mpr hd
  simp only [directionalForce, fs, fl, hneg, ite_false, zero_mul, zero_smul, add_zero]

example : IsSteadyState (kuckenChampodForce fR fA (1 / 2)) (lineConfig 2 3) :=
  (parallelLines_steadyState 2 3 (by norm_num) (by norm_num) fR fA fs fl (1 / 2)
    (by norm_num) (by norm_num) hKC hDir).1

example : IsSteadyState (directionalForce fs fl) (lineConfig 2 3) :=
  (parallelLines_steadyState 2 3 (by norm_num) (by norm_num) fR fA fs fl (1 / 2)
    (by norm_num) (by norm_num) hKC hDir).2

example : ∑ k ∈ Finset.univ.erase (0 : Fin (2 * 3)),
    kuckenChampodForce fR fA (1 / 2) (torusDisp (lineConfig 2 3 0 - lineConfig 2 3 k)) = 0 :=
  (parallelLines_steadyState 2 3 (by norm_num) (by norm_num) fR fA fs fl (1 / 2)
    (by norm_num) (by norm_num) hKC hDir).1 0

example : ∑ k ∈ Finset.univ.erase (0 : Fin (2 * 3)),
    directionalForce fs fl (torusDisp (lineConfig 2 3 0 - lineConfig 2 3 k)) = 0 :=
  (parallelLines_steadyState 2 3 (by norm_num) (by norm_num) fR fA fs fl (1 / 2)
    (by norm_num) (by norm_num) hKC hDir).2 0

example : IsSteadyState (kuckenChampodForce fR fA (1 / 2)) (lineConfig 3 2) :=
  (parallelLines_steadyState 3 2 (by norm_num) (by norm_num) fR fA fs fl (1 / 2)
    (by norm_num) (by norm_num) hKC hDir).1

example : IsSteadyState (directionalForce fs fl) (lineConfig 3 2) :=
  (parallelLines_steadyState 3 2 (by norm_num) (by norm_num) fR fA fs fl (1 / 2)
    (by norm_num) (by norm_num) hKC hDir).2

private theorem td_c0 :
    torusDisp (lineConfig 3 2 0 - lineConfig 3 2 2) 0 = -1 / 3 := by
  have hv0 : (0 : Fin (3 * 2)).val = 0 := by decide
  have hv2 : (2 : Fin (3 * 2)).val = 2 := by decide
  have hx0 : lineConfig 3 2 0 0 = 0 := by
    simp only [lineConfig, hv0]
    norm_num
  have hx2 : lineConfig 3 2 2 0 = 1 / 3 := by
    simp only [lineConfig, hv2]
    norm_num
  have hdiff : (lineConfig 3 2 0 - lineConfig 3 2 2) 0 = -1 / 3 := by
    have hrfl : (lineConfig 3 2 0 - lineConfig 3 2 2) 0
        = lineConfig 3 2 0 0 - lineConfig 3 2 2 0 := rfl
    rw [hrfl, hx0, hx2]
    norm_num
  have hwrap : torusDisp (lineConfig 3 2 0 - lineConfig 3 2 2) 0
      = (lineConfig 3 2 0 - lineConfig 3 2 2) 0
        - ((round ((lineConfig 3 2 0 - lineConfig 3 2 2) 0) : ℤ) : ℝ) := rfl
  rw [hwrap, hdiff]
  have hr : round (-1 / 3 : ℝ) = 0 := by
    rw [round_eq, Int.floor_eq_iff]
    norm_num
  rw [hr]
  norm_num

private theorem td_c1 :
    torusDisp (lineConfig 3 2 0 - lineConfig 3 2 2) 1 = 0 := by
  have hv0 : (0 : Fin (3 * 2)).val = 0 := by decide
  have hv2 : (2 : Fin (3 * 2)).val = 2 := by decide
  have hx0 : lineConfig 3 2 0 1 = 0 := by
    simp only [lineConfig, hv0]
    norm_num
  have hx2 : lineConfig 3 2 2 1 = 0 := by
    simp only [lineConfig, hv2]
    norm_num
  have hdiff : (lineConfig 3 2 0 - lineConfig 3 2 2) 1 = 0 := by
    have hrfl : (lineConfig 3 2 0 - lineConfig 3 2 2) 1
        = lineConfig 3 2 0 1 - lineConfig 3 2 2 1 := rfl
    rw [hrfl, hx0, hx2]
    norm_num
  have hwrap : torusDisp (lineConfig 3 2 0 - lineConfig 3 2 2) 1
      = (lineConfig 3 2 0 - lineConfig 3 2 2) 1
        - ((round ((lineConfig 3 2 0 - lineConfig 3 2 2) 1) : ℤ) : ℝ) := rfl
  rw [hwrap, hdiff, round_zero]
  norm_num

private theorem tdm_c0 :
    torusDisp (lineConfig 3 2 0 - lineConfig 3 2 4) 0 = 1 / 3 := by
  have hv0 : (0 : Fin (3 * 2)).val = 0 := by decide
  have hv4 : (4 : Fin (3 * 2)).val = 4 := by decide
  have hx0 : lineConfig 3 2 0 0 = 0 := by
    simp only [lineConfig, hv0]
    norm_num
  have hx4 : lineConfig 3 2 4 0 = 2 / 3 := by
    simp only [lineConfig, hv4]
    norm_num
  have hdiff : (lineConfig 3 2 0 - lineConfig 3 2 4) 0 = -2 / 3 := by
    have hrfl : (lineConfig 3 2 0 - lineConfig 3 2 4) 0
        = lineConfig 3 2 0 0 - lineConfig 3 2 4 0 := rfl
    rw [hrfl, hx0, hx4]
    norm_num
  have hwrap : torusDisp (lineConfig 3 2 0 - lineConfig 3 2 4) 0
      = (lineConfig 3 2 0 - lineConfig 3 2 4) 0
        - ((round ((lineConfig 3 2 0 - lineConfig 3 2 4) 0) : ℤ) : ℝ) := rfl
  rw [hwrap, hdiff]
  have hr : round (-2 / 3 : ℝ) = -1 := by
    rw [round_eq, Int.floor_eq_iff]
    norm_num
  rw [hr]
  norm_num

private theorem tdm_c1 :
    torusDisp (lineConfig 3 2 0 - lineConfig 3 2 4) 1 = 0 := by
  have hv0 : (0 : Fin (3 * 2)).val = 0 := by decide
  have hv4 : (4 : Fin (3 * 2)).val = 4 := by decide
  have hx0 : lineConfig 3 2 0 1 = 0 := by
    simp only [lineConfig, hv0]
    norm_num
  have hx4 : lineConfig 3 2 4 1 = 0 := by
    simp only [lineConfig, hv4]
    norm_num
  have hdiff : (lineConfig 3 2 0 - lineConfig 3 2 4) 1 = 0 := by
    have hrfl : (lineConfig 3 2 0 - lineConfig 3 2 4) 1
        = lineConfig 3 2 0 1 - lineConfig 3 2 4 1 := rfl
    rw [hrfl, hx0, hx4]
    norm_num
  have hwrap : torusDisp (lineConfig 3 2 0 - lineConfig 3 2 4) 1
      = (lineConfig 3 2 0 - lineConfig 3 2 4) 1
        - ((round ((lineConfig 3 2 0 - lineConfig 3 2 4) 1) : ℤ) : ℝ) := rfl
  rw [hwrap, hdiff, round_zero]
  norm_num

private theorem mirror_displ : torusDisp (lineConfig 3 2 0 - lineConfig 3 2 4)
    = -torusDisp (lineConfig 3 2 0 - lineConfig 3 2 2) := by
  ext i
  fin_cases i
  · simp only [Fin.mk_zero]
    have hneg : (-torusDisp (lineConfig 3 2 0 - lineConfig 3 2 2)) 0
        = -(torusDisp (lineConfig 3 2 0 - lineConfig 3 2 2) 0) := rfl
    rw [tdm_c0, hneg, td_c0]
    norm_num
  · simp only [Fin.mk_one]
    have hneg : (-torusDisp (lineConfig 3 2 0 - lineConfig 3 2 2)) 1
        = -(torusDisp (lineConfig 3 2 0 - lineConfig 3 2 2) 1) := rfl
    rw [tdm_c1, hneg, td_c1]
    norm_num

private theorem tnorm :
    ‖torusDisp (lineConfig 3 2 0 - lineConfig 3 2 2)‖ = 1 / 3 := by
  have hsq := EuclideanSpace.real_norm_sq_eq
    (torusDisp (lineConfig 3 2 0 - lineConfig 3 2 2))
  rw [Fin.sum_univ_two] at hsq
  have e0 : (torusDisp (lineConfig 3 2 0 - lineConfig 3 2 2)).ofLp 0 = -1 / 3 :=
    td_c0
  have e1 : (torusDisp (lineConfig 3 2 0 - lineConfig 3 2 2)).ofLp 1 = 0 := td_c1
  rw [e0, e1] at hsq
  have h2 : ‖torusDisp (lineConfig 3 2 0 - lineConfig 3 2 2)‖ ^ 2
      = (1 / 3 : ℝ) ^ 2 := by
    rw [hsq]
    norm_num
  have hnn : 0 ≤ ‖torusDisp (lineConfig 3 2 0 - lineConfig 3 2 2)‖ := norm_nonneg _
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp h2) with h | h
  · exact h
  · rw [h] at hnn
    norm_num at hnn

private theorem test_inner_s (d : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ sVec d = d 1 := by
  simp [sVec, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply]

private theorem test_inner_l (d : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ lVec d = d 0 := by
  simp [lVec, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply]

private theorem test_aniso0 (χ : ℝ) (d : EuclideanSpace ℝ (Fin 2)) :
    anisoTensor χ d 0 = d 0 := by
  simp only [anisoTensor, test_inner_s, test_inner_l]
  simp [sVec, lVec]

private theorem test_aniso1 (χ : ℝ) (d : EuclideanSpace ℝ (Fin 2)) :
    anisoTensor χ d 1 = χ * d 1 := by
  simp only [anisoTensor, test_inner_s, test_inner_l]
  simp [sVec, lVec]

private theorem test_kc0 (χ : ℝ) (d : EuclideanSpace ℝ (Fin 2)) :
    kuckenChampodForce fR fA χ d 0 = fR ‖d‖ * d 0 + fA ‖d‖ * d 0 := by
  simp only [kuckenChampodForce]
  simp [test_aniso0]

private theorem test_kc1 (χ : ℝ) (d : EuclideanSpace ℝ (Fin 2)) :
    kuckenChampodForce fR fA χ d 1 = fR ‖d‖ * d 1 + fA ‖d‖ * (χ * d 1) := by
  simp only [kuckenChampodForce]
  simp [test_aniso1]

private theorem test_kc_odd (χ : ℝ) (d : EuclideanSpace ℝ (Fin 2)) :
    kuckenChampodForce fR fA χ (-d) = -kuckenChampodForce fR fA χ d := by
  ext i
  fin_cases i
  · simp [test_kc0, norm_neg]
    ring
  · simp [test_kc1, norm_neg]
    ring

example : kuckenChampodForce fR fA (1 / 2)
    (torusDisp (lineConfig 3 2 0 - lineConfig 3 2 2)) ≠ 0 := by
  have hc0 := test_kc0 (1 / 2) (torusDisp (lineConfig 3 2 0 - lineConfig 3 2 2))
  rw [tnorm, td_c0] at hc0
  have hlt : (1 / 3 : ℝ) < 1 / 2 := by norm_num
  simp only [fR, fA, hlt, ite_true] at hc0
  norm_num at hc0
  intro hzero
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hzero
  rw [hc0] at h1
  have h2 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
  rw [h2] at h1
  norm_num at h1

example : kuckenChampodForce fR fA (1 / 2) (torusDisp (lineConfig 3 2 0 - lineConfig 3 2 2))
    + kuckenChampodForce fR fA (1 / 2) (torusDisp (lineConfig 3 2 0 - lineConfig 3 2 4)) = 0 := by
  rw [mirror_displ, test_kc_odd]
  simp

end DomainsTest.Biology.AnisotropicParallelLines
