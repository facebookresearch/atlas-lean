/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.ThreeStateAutomaton.StripBump
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Boundary and normalization tests for the spiking-strip input -/

namespace DomainsTest.Biology.Neuroscience.ThreeStateAutomaton

open Domains.Biology.Neuroscience.ThreeStateAutomaton MeasureTheory Set Filter

private theorem oneTriple (r : Fin 3) :
    phaseStrips 0 3 1 r = Ico (r : ℝ) (r + 1) := by simp [phaseStrips]

private theorem oneSpiking : phaseStrips 0 3 1 2 = Ico 2 3 := by norm_num [oneTriple]

-- Half-open strips send a shared endpoint to the next state.
private theorem stripBoundaries :
    1 ∉ phaseStrips 0 3 1 0 ∧ 1 ∈ phaseStrips 0 3 1 1 ∧
    2 ∈ phaseStrips 0 3 1 2 ∧ 3 ∉ phaseStrips 0 3 1 2 := by norm_num [oneTriple, Set.mem_Ico]

private theorem zeroTriples (W : ℝ → ℝ) (κ a b x : ℝ) : stripInput W κ a b 0 x = 0 := by
  simp [stripInput, phaseStrips]

private theorem emptyArc (W : ℝ → ℝ) (κ a x : ℝ) (m : ℕ) : stripInput W κ a a m x = 0 := by
  simp [stripInput, phaseStrips]

-- With circumference six, normalized Haar would give 1/3, not 2. The zero-triple input
-- cannot represent a positive triple count, either.
private theorem arcLengthNotHaar (x : ℝ) :
    stripInput (fun _ ↦ 1) 2 0 3 1 x = 2 ∧
    stripInput (fun _ ↦ 1) 2 0 3 1 x ≠ 2 / 6 ∧
    stripInput (fun _ ↦ 1) 2 0 3 0 x ≠ bumpInput (fun _ ↦ 1) 2 0 3 x := by
  rw [zeroTriples]; norm_num [stripInput, oneSpiking, bumpInput, Measure.real, Real.volume_Ico]

-- A nonconstant input distinguishes the actual last third from the first and middle ones.
private theorem lastThird : stripInput (fun r ↦ r) 2 0 3 1 3 = 1 := by
  rw [stripInput, oneSpiking, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (2 : ℝ) ≤ 3)]
  have eqn := intervalIntegral.integral_comp_sub_left (a := (2 : ℝ)) (b := 3) (fun r : ℝ ↦ r) 3
  rw [eqn]; norm_num [integral_id]

private theorem twoTriples : phaseStrips 0 6 2 2 = Ico 2 3 ∪ Ico 5 6 := by
  have hr : Finset.range 2 = {0, 1} := by decide
  ext y
  norm_num [phaseStrips, hr, Set.mem_Ico, or_comm]

private theorem sharpAffineBound :
    |stripInput (fun r ↦ r) 2 0 3 1 3 - bumpInput (fun r ↦ r) 2 0 3 3| = 2 := by
  rw [lastThird, bumpInput]
  have eqn := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 3) (fun r : ℝ ↦ r) 3
  rw [eqn]; norm_num [integral_id]

private theorem periodicSeam (r : ℝ) :
    synapticKernel 4 1 4 1 1 (r + 2 * 4 : ℝ) = synapticKernel 4 1 4 1 1 r := by
  rw [AddCircle.coe_add_period]

private noncomputable def W (r : ℝ) : ℝ := synapticKernel 4 1 4 1 1 r

-- Both Gaussian components are nonzero and have distinct widths. This is the actual threshold
-- of an admissible width, not a postulated crossing. The translated interval straddles the seam.
private theorem realGaussianExample : ∃ h : ℝ, 0 < h ∧
    bumpInput W 3 (63/16) (65/16) (63/16) = h ∧ bumpInput W 3 (63/16) (65/16) (65/16) = h := by
  let Δ : ℝ := 1/8
  let h := ∫ y in (0 : ℝ)..Δ, W y
  have hc : Continuous W :=
    (uniformContinuous_synapticKernel (by norm_num : (0 : ℝ) < 4) 1 4 1 1).continuous
  have hpos : 0 < h := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (hc.intervalIntegrable ..) _ (by norm_num [Δ])
    intro y hy
    obtain ⟨h0, h1⟩ : 0 < y ∧ y < 1/8 := hy
    have hsq : y ^ 2 ≤ 1/64 := by nlinarith [mul_self_le_mul_self h0.le h1.le]
    rw [W, synapticKernel_fundamental (by norm_num) _ _ _ _ (by rw [abs_of_nonneg h0.le]; linarith)]
    have hex := Real.add_one_le_exp (-4 * 4 * y ^ 2)
    have hib := Real.exp_le_one_iff.mpr (show -4 * 1 * y ^ 2 ≤ 0 by nlinarith [sq_nonneg y])
    have hs : Real.sqrt 4 = 2 := by exact Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num) |>.mpr (by norm_num)
    norm_num [hs] at ⊢; norm_num only [neg_mul, Nat.reduceMul, one_mul] at hex hib
    linarith
  refine ⟨h, hpos, ?_⟩
  have e := synapticKernel_endpoints 4 1 4 1 1 (κ := 3) (h := h) (Δ := Δ) rfl (63/16)
  change bumpInput W 3 _ (63/16 + Δ) _ = h ∧ bumpInput W 3 _ (63/16 + Δ) (63/16 + Δ) = h at e
  rwa [show 63/16 + Δ = (65/16 : ℝ) by norm_num [Δ]] at e

private theorem realGaussianUniform : TendstoUniformly (stripInput W 3 (63/16) (65/16))
    (bumpInput W 3 (63/16) (65/16)) atTop :=
  tendstoUniformly_stripInput (uniformContinuous_synapticKernel (by norm_num) 1 4 1 1)
    (by norm_num) (by norm_num)

end DomainsTest.Biology.Neuroscience.ThreeStateAutomaton
