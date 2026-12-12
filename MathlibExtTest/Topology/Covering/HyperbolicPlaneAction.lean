/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.HyperbolicPlaneCharts
import MathlibExt.Topology.Covering.HyperbolicPlaneFundamentalGroup

/-! # Orbit representatives, chart overlap, and independent loops -/

open Set Function Filter Topology CategoryTheory HyperbolicPlaneAction
open scoped HyperbolicPlaneAction

noncomputable section
namespace DilationCoverTest

private abbrev east := horizontal 1 one_ne_zero
private abbrev west := horizontal (-1) (by norm_num)
private abbrev south := vertical (-1) (by norm_num)

-- Positive and negative horizontal orbits are separate, but east and south have a
-- common convergent sequence despite being distinct closed points.
example : project east ≠ project west ∧ project east ≠ project south ∧
    IsClosed ({project east} : Set Space) ∧ ∃ u : ℕ → Space,
      Tendsto u atTop (𝓝 (project east)) ∧ Tendsto u atTop (𝓝 (project south)) := by
  have : T1Space Space := HyperbolicPlaneAction.t1Space
  have h₁ : project east ∈ range (cylinder false false) := (mem_cylinder_iff ..).mpr zero_lt_one
  have h₂ : project west ∉ range (cylinder false false) := fun h =>
    (by norm_num : ¬ (0 : ℝ) < -1) ((mem_cylinder_iff ..).mp h)
  obtain ⟨hne, u, hE, hS⟩ := axis_limits 1 (-1) one_ne_zero (by norm_num)
  exact ⟨fun h => h₂ (h ▸ h₁), hne, isClosed_singleton, u, hE, hS⟩

-- A full period identifies east with (2,0), whereas its half-period has not yet returned.
example : project (move 1 east) = project east ∧
    (move 1 east).val = (2, 0) ∧ project (move (1 / 2) east) ≠ project east := by
  refine ⟨by simpa only [Int.cast_one] using project_move 1 east, ?_, ?_⟩
  · have he := one_vadd east
    change (move ((1 : ℤ) : ℝ) east).val = _ at he
    simpa [horizontal] using he
  · intro h; obtain ⟨n, hn⟩ := (project_eq_iff ..).mp h
    have e := congrArg (clock false) hn
    have h₀ : coord false east ≠ 0 := one_ne_zero
    rw [clock_move false east h₀, clock_move false east h₀] at e
    have pos : (0 : ℤ) < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
    have lt : n < (1 : ℤ) := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
    omega

-- The two positive charts describe the same orbit at height u via different phase
-- coordinates. For u = exp(log(2)/2) this is a genuine half-period change, not a full turn.
example : let u := Real.exp (period / 2)
    cylinder false false (0, u) = cylinder true false (((period / 2 : ℝ) : AddCircle period), u) ∧
      ((period / 2 : ℝ) : AddCircle period) ≠ 0 := by
  intro u
  refine ⟨?_, ?_⟩
  · simpa only [u, Real.log_exp, sub_zero, AddCircle.coe_zero] using
      cylinder_overlap 0 u (Real.exp_pos _)
  · intro he; obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff period).mp he
    rw [zsmul_eq_mul] at hn
    have heq : (n : ℝ) = 1 / 2 := (mul_right_cancel₀ period_pos.ne')
      (show (n : ℝ) * period = (1 / 2) * period by linarith)
    have lo : (0 : ℤ) < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
    have hi : n < (1 : ℤ) := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
    omega

private abbrev turn := FundamentalGroup.map projection east (.of (.mk (rotationLoop east)))
private abbrev shift := periodClass east

-- A mixed loop goes three negative turns around the puncture and two positive dilation
-- periods. Its lift upstairs is not closed; neither integer is an artefact of notation.
example : let g := turn ^ (-3 : ℤ) * shift ^ (2 : ℤ)
    fundamentalGroupIso east g = (Multiplicative.ofAdd (-3), Multiplicative.ofAdd 2) ∧
      displacement east g = Multiplicative.ofAdd 2 ∧ g ≠ 1 := by
  intro g
  have h : fundamentalGroupIso east g = (Multiplicative.ofAdd (-3), Multiplicative.ofAdd 2) := by
    dsimp only [g]; rw [map_mul, map_zpow, map_zpow, fundamentalGroupIso_rotation,
      fundamentalGroupIso_period]
    apply Prod.ext <;> change Multiplicative.ofAdd _ = Multiplicative.ofAdd _ <;> norm_num
  have d := (fundamentalGroupIso_displacement east g).symm.trans (congrArg Prod.snd h)
  exact ⟨h, d, fun he => by rw [he, map_one] at d; exact (by decide : (0 : ℤ) ≠ 2) d⟩

end DilationCoverTest
