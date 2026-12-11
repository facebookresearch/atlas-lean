/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.CatalystSlabEffectiveness
import Domains.Chemistry.Transport.CatalystSlab

/-!
# Tests of the slab effectiveness factor

The instance `D = 1`, `k = 2`, `L = 3`, `cs = 4` has Thiele modulus `3 * sqrt (2 / 1)`;
its positivity, mean rate, flux form and reaction-flux balance are checked, `0 < η < 1` is
derived, and the factor bounds, the limits at infinity and zero, and the continuous extension
are exercised on non-degenerate values.
-/

namespace DomainsTest.Chemistry.CatalystSlabEffectiveness

open Chemistry.Transport Filter Set
open scoped Topology

private lemma bvp_tuple : ∃ c' : ℝ → ℝ,
    (∀ x ∈ Icc 0 3, HasDerivWithinAt (fun x : ℝ ↦ 4 * Real.cosh (3 * Real.sqrt (2/1) * x / 3) /
      Real.cosh (3 * Real.sqrt (2/1))) (c' x) (Icc 0 3) x) ∧
    (∀ x ∈ Icc 0 3, HasDerivWithinAt c' (2 * (4 * Real.cosh (3 * Real.sqrt (2/1) * x / 3) /
      Real.cosh (3 * Real.sqrt (2/1))) / 1) (Icc 0 3) x) ∧
    c' 0 = 0 ∧ (fun x : ℝ ↦ 4 * Real.cosh (3 * Real.sqrt (2/1) * x / 3) /
      Real.cosh (3 * Real.sqrt (2/1))) 3 = 4 := by
  refine (firstOrderReactionDiffusion_slab_iff (D := 1) (k := 2) (L := 3) (by norm_num)
    (by norm_num) (by norm_num) 4 _).mpr ?_
  intro x hx
  simp only [ite_eq_right (show (2:ℝ) ≠ 0 by norm_num)]

private noncomputable def testDeriv : ℝ → ℝ := Classical.choose bvp_tuple

private lemma testDeriv_hyps :
    (∀ x ∈ Icc 0 3, HasDerivWithinAt (fun x : ℝ ↦ 4 * Real.cosh (3 * Real.sqrt (2/1) * x / 3) /
      Real.cosh (3 * Real.sqrt (2/1))) (testDeriv x) (Icc 0 3) x) ∧
    (∀ x ∈ Icc 0 3, HasDerivWithinAt testDeriv (2 * (4 * Real.cosh (3 * Real.sqrt (2/1) * x / 3) /
      Real.cosh (3 * Real.sqrt (2/1))) / 1) (Icc 0 3) x) ∧
    testDeriv 0 = 0 ∧ (fun x : ℝ ↦ 4 * Real.cosh (3 * Real.sqrt (2/1) * x / 3) /
      Real.cosh (3 * Real.sqrt (2/1))) 3 = 4 :=
  Classical.choose_spec bvp_tuple

/-- The Thiele modulus `3 * sqrt (2 / 1)` of the test slab is positive. -/
example : 0 < (3:ℝ) * Real.sqrt (2 / 1) := by
  obtain ⟨hc, hc', hmid, hsurf⟩ := testDeriv_hyps
  exact (effectivenessFactor_slab (D := 1) (k := 2) (L := 3) (cs := 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hc hc' hmid hsurf).1

/-- The mean rate of the test slab equals `tanh Φ / Φ`. -/
example : (1 / 3) * ∫ x in 0..3, 2 * (4 * Real.cosh (3 * Real.sqrt (2/1) * x / 3) /
    Real.cosh (3 * Real.sqrt (2/1))) / (2 * 4) =
    Real.tanh (3 * Real.sqrt (2/1)) / (3 * Real.sqrt (2/1)) := by
  obtain ⟨hc, hc', hmid, hsurf⟩ := testDeriv_hyps
  exact (effectivenessFactor_slab (D := 1) (k := 2) (L := 3) (cs := 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hc hc' hmid hsurf).2.1

/-- The mean rate of the test slab lies strictly between zero and one. -/
example : 0 < (1 / 3) * ∫ x in 0..3, 2 * (4 * Real.cosh (3 * Real.sqrt (2/1) * x / 3) /
    Real.cosh (3 * Real.sqrt (2/1))) / (2 * 4) ∧
    (1 / 3) * ∫ x in 0..3, 2 * (4 * Real.cosh (3 * Real.sqrt (2/1) * x / 3) /
    Real.cosh (3 * Real.sqrt (2/1))) / (2 * 4) < 1 := by
  obtain ⟨hc, hc', hmid, hsurf⟩ := testDeriv_hyps
  have hthm := effectivenessFactor_slab (D := 1) (k := 2) (L := 3) (cs := 4) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hc hc' hmid hsurf
  have hη : (1 / 3) * ∫ x in 0..3, 2 * (4 * Real.cosh (3 * Real.sqrt (2/1) * x / 3) /
      Real.cosh (3 * Real.sqrt (2/1))) / (2 * 4) =
      Real.tanh (3 * Real.sqrt (2/1)) / (3 * Real.sqrt (2/1)) := hthm.2.1
  have hΦ : (0:ℝ) < 3 * Real.sqrt (2/1) := mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  have hb := hthm.2.2.2.2.1 (3 * Real.sqrt (2/1)) hΦ
  rw [hη]
  exact hb

/-- The mean rate of the test slab equals its surface-flux ratio. -/
example : (1 / 3) * ∫ x in 0..3, 2 * (4 * Real.cosh (3 * Real.sqrt (2/1) * x / 3) /
    Real.cosh (3 * Real.sqrt (2/1))) / (2 * 4) = 1 * testDeriv 3 / (2 * 3 * 4) := by
  obtain ⟨hc, hc', hmid, hsurf⟩ := testDeriv_hyps
  exact (effectivenessFactor_slab (D := 1) (k := 2) (L := 3) (cs := 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hc hc' hmid hsurf).2.2.1

/-- The total reaction rate of the test slab equals its surface flux. -/
example : (∫ x in 0..3, 2 * (4 * Real.cosh (3 * Real.sqrt (2/1) * x / 3) /
    Real.cosh (3 * Real.sqrt (2/1)))) = 1 * testDeriv 3 := by
  obtain ⟨hc, hc', hmid, hsurf⟩ := testDeriv_hyps
  exact (effectivenessFactor_slab (D := 1) (k := 2) (L := 3) (cs := 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hc hc' hmid hsurf).2.2.2.1

/-- At modulus one the factor is strictly between zero and one. -/
example : 0 < Real.tanh 1 / 1 ∧ Real.tanh 1 / 1 < 1 := by
  obtain ⟨hc, hc', hmid, hsurf⟩ := testDeriv_hyps
  exact (effectivenessFactor_slab (D := 1) (k := 2) (L := 3) (cs := 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hc hc' hmid hsurf).2.2.2.2.1 1 one_pos

/-- The factor tends to zero at infinity, through its equivalence with `1 / Φ`. -/
example : Tendsto (fun φ : ℝ ↦ Real.tanh φ / φ) atTop (𝓝 0) := by
  obtain ⟨hc, hc', hmid, hsurf⟩ := testDeriv_hyps
  have heq := (effectivenessFactor_slab (D := 1) (k := 2) (L := 3) (cs := 4) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hc hc' hmid hsurf).2.2.2.2.2.2.1
  have hlim : Tendsto (fun φ : ℝ ↦ 1 / φ) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero
  exact heq.symm.tendsto_nhds hlim

/-- The hyperbolic tangent tends to one at infinity, through `Φ * g Φ`. -/
example : Tendsto Real.tanh atTop (𝓝 1) := by
  obtain ⟨hc, hc', hmid, hsurf⟩ := testDeriv_hyps
  have h6 := (effectivenessFactor_slab (D := 1) (k := 2) (L := 3) (cs := 4) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hc hc' hmid hsurf).2.2.2.2.2.1
  have heq : (fun φ : ℝ ↦ φ * (Real.tanh φ / φ)) =ᶠ[atTop] Real.tanh := by
    filter_upwards [eventually_ne_atTop (0:ℝ)] with φ hφ
    have hcalc : φ * (Real.tanh φ / φ) = Real.tanh φ := by
      rw [mul_comm, div_mul_cancel₀ _ hφ]
    exact hcalc
  exact Tendsto.congr' heq h6

/-- The continuous extension is continuous at two and agrees with the factor there. -/
example : ContinuousAt (fun φ : ℝ ↦ if φ = 0 then (1:ℝ) else Real.tanh φ / φ) 2 ∧
    (fun φ : ℝ ↦ if φ = 0 then (1:ℝ) else Real.tanh φ / φ) 2 = Real.tanh 2 / 2 := by
  obtain ⟨hc, hc', hmid, hsurf⟩ := testDeriv_hyps
  refine ⟨((effectivenessFactor_slab (D := 1) (k := 2) (L := 3) (cs := 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hc hc' hmid hsurf).2.2.2.2.2.2.2.2.1).continuousAt, ?_⟩
  simp only [ite_eq_right (show (2:ℝ) ≠ 0 by norm_num)]

/-- The continuous extension takes value one at zero. -/
example : (fun φ : ℝ ↦ if φ = 0 then (1:ℝ) else Real.tanh φ / φ) 0 = 1 := by
  obtain ⟨hc, hc', hmid, hsurf⟩ := testDeriv_hyps
  exact (effectivenessFactor_slab (D := 1) (k := 2) (L := 3) (cs := 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hc hc' hmid hsurf).2.2.2.2.2.2.2.2.2

/-- The continuous extension has limit one from the right, through the factor limit. -/
example : Tendsto (fun φ : ℝ ↦ if φ = 0 then (1:ℝ) else Real.tanh φ / φ)
    (𝓝[>] (0:ℝ)) (𝓝 1) := by
  obtain ⟨hc, hc', hmid, hsurf⟩ := testDeriv_hyps
  have h8 := (effectivenessFactor_slab (D := 1) (k := 2) (L := 3) (cs := 4) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hc hc' hmid hsurf).2.2.2.2.2.2.2.1
  have heq : (fun φ : ℝ ↦ Real.tanh φ / φ) =ᶠ[𝓝[>] (0:ℝ)]
      (fun φ : ℝ ↦ if φ = 0 then (1:ℝ) else Real.tanh φ / φ) := by
    filter_upwards [self_mem_nhdsWithin] with φ hφ
    have hφ' : φ ≠ 0 := ne_of_gt (mem_Ioi.mp hφ)
    simp only [ite_eq_right hφ']
  exact Tendsto.congr' heq h8

end DomainsTest.Chemistry.CatalystSlabEffectiveness
