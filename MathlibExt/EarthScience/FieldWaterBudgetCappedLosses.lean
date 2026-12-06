/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.ODE.ExistUnique
import MathlibExt.Analysis.ODE.MaximalSolution
import MathlibExt.Analysis.ODE.ThresholdBarrier

/-!
# Field water budget with capped losses

For continuous nonnegative precipitation, irrigation, potential evapotranspiration and
potential runoff, positive time constants, and nonnegative drainage coefficient and field
capacity, the capped-loss field is continuous in time and globally Lipschitz in depth. Its
solutions exist globally for every initial depth and are unique forward in time. Nonnegative
initial depth remains nonnegative, and multiplying a solution by a fixed positive area gives
the volume budget. The losses vanish at zero. The proof uses global ODE existence, interval
uniqueness and a comparison barrier for the negative depth.

Sources: R. G. Allen, L. S. Pereira, D. Raes and M. Smith, *Crop Evapotranspiration*, FAO
Irrigation and Drainage Paper 56, 1998, Chapter 8, the soil water stress coefficient
(Equations 80-81) and the root-zone water balance (Equations 85 and 88),
`https://www.fao.org/3/x0490e/x0490e0e.htm`; the model here is adapted from it.
G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
Mathematics 140, American Mathematical Society, 2012, Theorem 1.3 (§1.5), Theorem 2.2 (§2.2)
and Corollary 2.6 (§2.3).
-/

namespace MathlibExt.EarthScience

/-- Let `P` (precipitation), `I` (irrigation), `Ep` (potential evapotranspiration) and `Rp`
(potential runoff) be continuous nonnegative functions of time, let `τE, τR > 0` be time
constants, `kD ≥ 0` a drainage coefficient and `Sfc ≥ 0` the field capacity. For soil-water
depth `s`, the capped losses are `ETa t s = min (Ep t) (max s 0 / τE)` (actual
evapotranspiration), `RO t s = min (Rp t) (max s 0 / τR)` (runoff) and
`DR s = kD * max (s - Sfc) 0` (drainage), and the field is
`F t s = P t + I t - ETa t s - RO t s - DR s`. A solution is a function `S` with
`S' t = F t (S t)` (two-sided derivative) at every `t ≥ 0`. Then:

1. all losses vanish at zero depth: `ETa t 0 = 0`, `RO t 0 = 0` and `DR 0 = 0`;
2. the field is continuous in time at each fixed depth and globally Lipschitz in depth,
   uniformly in time;
3. for every initial depth `S₀` there is a solution on `[0, ∞)` with `S 0 = S₀`, unique
   forward in time;
4. every solution with `S 0 ≥ 0` stays nonnegative on `[0, ∞)`;
5. for every fixed area `A > 0`, the volume `V t = A * S t` of a solution satisfies
   `V' t = A * F t (S t)` on `[0, ∞)`.

The model allows depth above field capacity and states no crop-yield response.

The model is a continuous-time adaptation of the FAO-56 root-zone water balance: R. G. Allen,
L. S. Pereira, D. Raes and M. Smith, *Crop Evapotranspiration*, FAO Irrigation and Drainage
Paper 56, 1998, Chapter 8, the soil water stress coefficient (Equations 80-81) and the root-zone
water balance (Equations 85 and 88), `https://www.fao.org/3/x0490e/x0490e0e.htm`. FAO-56 keeps a
daily balance of the root-zone depletion; the capped continuous losses above replace its daily
steps, and FAO-56 states no existence, uniqueness or invariance result.

Existence on `[0, ∞)` follows from the Picard–Lindelöf theorem with a global Lipschitz constant,
and forward uniqueness and nonnegativity from the comparison theorem (the field is at least
`P t + I t ≥ 0` at every depth `s ≤ 0`): G. Teschl, *Ordinary Differential Equations and
Dynamical Systems*, Graduate Studies in Mathematics 140, American Mathematical Society, 2012,
Theorem 1.3 (§1.5), Theorem 2.2 (§2.2) and Corollary 2.6 (§2.3). -/
public theorem field_water_budget_capped_losses
    (P I Ep Rp : ℝ → ℝ)
    (hPcont : Continuous P) (hPnn : ∀ t, 0 ≤ P t)
    (hIcont : Continuous I) (hInn : ∀ t, 0 ≤ I t)
    (hEpcont : Continuous Ep) (hEpnn : ∀ t, 0 ≤ Ep t)
    (hRpcont : Continuous Rp) (hRpnn : ∀ t, 0 ≤ Rp t)
    {τE τR kD Sfc : ℝ} (hτE : 0 < τE) (hτR : 0 < τR)
    (hkD : 0 ≤ kD) (hSfc : 0 ≤ Sfc) :
    let ETa : ℝ → ℝ → ℝ := fun t s => min (Ep t) (max s 0 / τE)
    let RO : ℝ → ℝ → ℝ := fun t s => min (Rp t) (max s 0 / τR)
    let DR : ℝ → ℝ := fun s => kD * max (s - Sfc) 0
    let F : ℝ → ℝ → ℝ := fun t s => P t + I t - ETa t s - RO t s - DR s
    let IsSol : (ℝ → ℝ) → Prop := fun S => ∀ t, 0 ≤ t → HasDerivAt S (F t (S t)) t
    (∀ t, ETa t 0 = 0 ∧ RO t 0 = 0) ∧
      DR 0 = 0 ∧
      (∀ s, Continuous fun t => F t s) ∧
      (∃ K : NNReal, ∀ t, LipschitzWith K fun s => F t s) ∧
      (∀ S₀, ∃ S : ℝ → ℝ, IsSol S ∧ S 0 = S₀) ∧
      (∀ S₁ S₂, IsSol S₁ → IsSol S₂ → S₁ 0 = S₂ 0 →
        ∀ t, 0 ≤ t → S₁ t = S₂ t) ∧
      (∀ S, IsSol S → 0 ≤ S 0 → ∀ t, 0 ≤ t → 0 ≤ S t) ∧
      ∀ A : ℝ, 0 < A → ∀ S : ℝ → ℝ, IsSol S → ∀ t, 0 ≤ t →
        HasDerivAt (fun s => A * S s) (A * F t (S t)) t
    := by
  dsimp only
  let F : ℝ → ℝ → ℝ := fun t s => P t + I t - min (Ep t) (max s 0 / τE) -
    min (Rp t) (max s 0 / τR) - kD * max (s - Sfc) 0
  have hzero (t s : ℝ) (hs : s ≤ 0) : F t s = P t + I t := by
    simp [F, max_eq_right hs, max_eq_right (by linarith : s - Sfc ≤ 0),
      min_eq_right (hEpnn t), min_eq_right (hRpnn t)]
  have hcont : Continuous (Function.uncurry F) := by
    change Continuous (fun p : ℝ × ℝ => P p.1 + I p.1 -
      min (Ep p.1) (max p.2 0 / τE) - min (Rp p.1) (max p.2 0 / τR) -
      kD * max (p.2 - Sfc) 0)
    fun_prop
  let K : NNReal := ⟨τE⁻¹ + τR⁻¹ + kD,
    add_nonneg (add_nonneg (inv_nonneg.mpr hτE.le) (inv_nonneg.mpr hτR.le)) hkD⟩
  have hK : ‖τE⁻¹‖₊ + ‖τR⁻¹‖₊ + ‖kD‖₊ = K := by
    apply NNReal.coe_injective
    change ‖τE⁻¹‖ + ‖τR⁻¹‖ + ‖kD‖ = τE⁻¹ + τR⁻¹ + kD
    simp [Real.norm_eq_abs, abs_of_pos hτE, abs_of_pos hτR, abs_of_nonneg hkD]
  have hLip : ∀ t, LipschitzWith K (F t) := by
    intro t
    have hE : LipschitzWith ‖τE⁻¹‖₊ (fun s : ℝ => min (Ep t) (max s 0 / τE)) := by
      simpa only [Function.comp_def, id_eq, smul_eq_mul, mul_comm, div_eq_mul_inv, mul_one] using
        ((lipschitzWith_smul (τE⁻¹)).comp (LipschitzWith.id.max_const 0)).const_min (Ep t)
    have hR : LipschitzWith ‖τR⁻¹‖₊ (fun s : ℝ => min (Rp t) (max s 0 / τR)) := by
      simpa only [Function.comp_def, id_eq, smul_eq_mul, mul_comm, div_eq_mul_inv, mul_one] using
        ((lipschitzWith_smul (τR⁻¹)).comp (LipschitzWith.id.max_const 0)).const_min (Rp t)
    have hShift : LipschitzWith 1 (fun s : ℝ => s - Sfc) := by
      simpa only [add_zero, id_eq] using LipschitzWith.id.sub (LipschitzWith.const Sfc)
    have hD : LipschitzWith ‖kD‖₊ (fun s : ℝ => kD * max (s - Sfc) 0) := by
      simpa only [Function.comp_def, smul_eq_mul, mul_one] using (lipschitzWith_smul kD).comp
        (hShift.max_const 0)
    simpa only [F, hK, zero_add] using
      (((LipschitzWith.const (P t + I t)).sub hE).sub hR).sub hD
  refine ⟨?_, ?_, ?_, ⟨K, hLip⟩, ?_, ?_, ?_, ?_⟩
  · intro t
    simp [min_eq_right (hEpnn t), min_eq_right (hRpnn t)]
  · simp [max_eq_right (by linarith : -Sfc ≤ 0)]
  · intro s
    exact hcont.comp (continuous_id.prodMk continuous_const)
  · intro S₀
    obtain ⟨S, hS, -⟩ :=
      MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz
        F 0 S₀ K hcont hLip
    exact ⟨S, fun t _ => hS.2 t, hS.1⟩
  · intro S₁ S₂ hS₁ hS₂ h0 t ht
    exact ODE_solution_unique_of_mem_Icc_right (v := F) (s := fun _ => Set.univ)
      (fun u _ => (hLip u).lipschitzOnWith)
      (fun u hu => (hS₁ u hu.1).continuousAt.continuousWithinAt)
      (fun u hu => (hS₁ u hu.1).hasDerivWithinAt) (fun _ _ => Set.mem_univ _)
      (fun u hu => (hS₂ u hu.1).continuousAt.continuousWithinAt)
      (fun u hu => (hS₂ u hu.1).hasDerivWithinAt) (fun _ _ => Set.mem_univ _)
      h0 ⟨ht, le_rfl⟩
  · intro S hS h0 t ht
    have hbound := MathlibExt.Analysis.ODE.ThresholdBarrier.le_of_deriv_le_mul_sub_Ici
      (f := fun u => -S u) (f' := fun u => -F u (S u)) (c := 0) (L := 0)
      (fun u hu => (hS u hu).neg) (neg_nonpos.mpr h0) (fun u _ hu _ => ?_) t ht
    · exact neg_nonpos.mp hbound
    · rw [hzero u (S u) (by linarith)]
      simpa only [zero_mul] using neg_nonpos.mpr (add_nonneg (hPnn u) (hInn u))
  · intro A _ S hS t ht
    exact (hS t ht).const_mul A

end MathlibExt.EarthScience
