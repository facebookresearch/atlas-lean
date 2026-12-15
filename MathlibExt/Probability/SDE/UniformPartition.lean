/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Uniform partitions for Taylor expansions

Freezing a continuous coefficient at a grid endpoint is valid even against an integrable
rather than a continuous density. The weighted Taylor expansion separates the continuous
noise path from the absolutely continuous drift and weight. Bounding the noise quadratic
sums and the drift variation suffices; there is no probability measure in these lemmas.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology

namespace MetaMathlibExt.Probability.SDE.UniformPartition

section TaylorAlongLine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma line_hasDerivAt (x v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x + s • v) v t := by
  simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).const_add x

private lemma deriv_apply_line {θ : E → ℝ} (hθ : ContDiff ℝ 2 θ) (x v : E) (t : ℝ) :
    deriv (fun s : ℝ => θ (x + s • v)) t = fderiv ℝ θ (x + t • v) v := by
  have h : HasFDerivAt θ (fderiv ℝ θ (x + t • v)) (x + t • v) :=
    (hθ.differentiable (by norm_num)).differentiableAt.hasFDerivAt
  exact (h.comp_hasDerivAt t (line_hasDerivAt x v t)).deriv

private lemma iteratedDeriv_two_line {θ : E → ℝ} (hθ : ContDiff ℝ 2 θ) (x v : E) (t : ℝ) :
    iteratedDeriv 2 (fun s : ℝ => θ (x + s • v)) t =
      bilinearIteratedFDerivTwo ℝ θ (x + t • v) v v := by
  have hθ' : ContDiff ℝ (1 + 1) θ := by
    rw [show (1 : WithTop ℕ∞) + 1 = 2 by norm_num]
    exact hθ
  let D := fderiv ℝ θ
  have hd : ContDiff ℝ 1 D :=
    ((contDiff_succ_iff_fderiv (n := 1) (f := θ)).mp hθ').2.2
  have h : HasFDerivAt D (fderiv ℝ D (x + t • v)) (x + t • v) :=
    (hd.differentiable one_ne_zero).differentiableAt.hasFDerivAt
  have he : deriv (fun s : ℝ => θ (x + s • v)) = fun s : ℝ => D (x + s • v) v :=
    funext (deriv_apply_line hθ x v)
  have hclm : HasDerivAt (fun s : ℝ => D (x + s • v)) (fderiv ℝ D (x + t • v) v) t :=
    h.comp_hasDerivAt t (line_hasDerivAt x v t)
  have hc := hclm.clm_apply (hasDerivAt_const t v)
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, he]
  change deriv (fun s : ℝ => D (x + s • v) v) t = fderiv ℝ D (x + t • v) v v
  simpa using hc.deriv

private lemma second_order_line {θ : E → ℝ} (hθ : ContDiff ℝ 2 θ) (x v : E) :
    ∃ u ∈ Ioo (0 : ℝ) 1,
      θ (x + v) - θ x - fderiv ℝ θ x v =
        (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 θ (x + u • v) ![v,v] := by
  let ℓ : ℝ → ℝ := fun s => θ (x + s • v)
  have hℓ : ContDiff ℝ 2 ℓ := hθ.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hne : (0 : ℝ) ≠ 1 := zero_ne_one
  obtain ⟨u, hu, ht⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1)
    hne hℓ.contDiffOn
  have hd : derivWithin ℓ (uIcc (0 : ℝ) 1) 0 = deriv ℓ 0 :=
    (hℓ.differentiable (by norm_num)).differentiableAt.derivWithin
      ((uniqueDiffOn_uIcc hne) 0 left_mem_uIcc)
  refine ⟨u, by simpa [uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hu, ?_⟩
  have hfirst : deriv ℓ 0 = fderiv ℝ θ x v := by
    simpa only [zero_smul, add_zero] using deriv_apply_line hθ x v 0
  have hsecond : iteratedDeriv 2 ℓ u = iteratedFDeriv ℝ 2 θ (x + u • v) ![v,v] :=
    (iteratedDeriv_two_line hθ x v u).trans
      (bilinearIteratedFDerivTwo_eq_iteratedFDeriv (𝕜 := ℝ) θ _ _ _)
  have hd' : derivWithin (fun s : ℝ => θ (x + s • v)) (Icc (0 : ℝ) 1) 0 =
      fderiv ℝ θ x v := by
    simpa only [ℓ, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hd.trans hfirst
  have heval : taylorWithinEval ℓ 1 (uIcc (0 : ℝ) 1) 0 1 = θ x + fderiv ℝ θ x v := by
    simp [taylorWithinEval_succ, ℓ, hd']
  rw [heval] at ht
  have hTaylor : θ (x + v) - (θ x + fderiv ℝ θ x v) =
      iteratedFDeriv ℝ 2 θ (x + u • v) ![v,v] / 2 := by
    simpa [hsecond, ℓ] using ht
  linarith only [hTaylor]

private lemma second_order_line_error {θ : E → ℝ} (hθ : ContDiff ℝ 2 θ) (x v : E)
    {ε : ℝ}
    (hD : ∀ u ∈ Ioo (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 2 θ (x + u • v) - iteratedFDeriv ℝ 2 θ x‖ ≤ ε) :
    |θ (x + v) - θ x - (fderiv ℝ θ x v +
      (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 θ x ![v,v])| ≤ ε / 2 * ‖v‖ ^ 2 := by
  obtain ⟨u, hu, ht⟩ := second_order_line hθ x v
  let A := iteratedFDeriv ℝ 2 θ (x + u • v) - iteratedFDeriv ℝ 2 θ x
  have hb : ‖A ![v,v]‖ ≤ ε * ‖v‖ ^ 2 := by
    calc
      _ ≤ ‖A‖ * ∏ i : Fin 2, ‖(![v,v] : Fin 2 → E) i‖ := A.le_opNorm _
      _ = ‖A‖ * ‖v‖ ^ 2 := by simp [Fin.prod_univ_two, pow_two]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hD u hu) (sq_nonneg _)
  have he : θ (x + v) - θ x - (fderiv ℝ θ x v +
      (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 θ x ![v,v]) = (1 / 2 : ℝ) * A ![v,v] := by
    simp only [A, sub_apply]
    linarith only [ht]
  rw [he, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), ← Real.norm_eq_abs]
  have := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 1 / 2)
  linarith only [this]

end TaylorAlongLine

section UniformGrid

/-- The `i`-th point of the grid of `n` equal intervals on `[0,T]`.

Source: derived here. -/
noncomputable def grid (T : ℝ) (n i : ℕ) : ℝ := T * i / n

private lemma grid_zero (T : ℝ) (n : ℕ) : grid T n 0 = 0 := by simp [grid]

private lemma grid_top (T : ℝ) {n : ℕ} (hn : n ≠ 0) : grid T n n = T := by
  simp [grid, hn]

lemma grid_mono {T : ℝ} (hT : 0 ≤ T) (n : ℕ) : Monotone (grid T n) := by
  intro i j hij
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hij) hT) (Nat.cast_nonneg n)

lemma grid_diff (T : ℝ) (n i : ℕ) : grid T n (i + 1) - grid T n i = T / n := by
  simp only [grid, Nat.cast_add, Nat.cast_one]
  ring

private lemma grid_mem {T : ℝ} (hT : 0 ≤ T) {n i : ℕ} (hn : n ≠ 0) (hi : i ≤ n) :
    grid T n i ∈ Icc 0 T := by
  have hm := grid_mono hT n
  constructor
  · rw [← grid_zero T n]
    exact hm (Nat.zero_le i)
  · exact (hm hi).trans_eq (grid_top T hn)

private lemma grid_subinterval {T : ℝ} (hT : 0 ≤ T) {n i : ℕ} (hn : n ≠ 0) (hi : i < n) :
    uIcc (grid T n i) (grid T n (i + 1)) ⊆ uIcc 0 T := by
  rw [uIcc_of_le hT]
  exact uIcc_subset_Icc (grid_mem hT hn hi.le) (grid_mem hT hn hi)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Freeze a continuous linear coefficient at either endpoint of each interval. The remaining
factor is only integrable, not assumed continuous or bounded.

Source: derived here. -/
lemma tendsto_integral_grid_apply (L : ℝ → E →L[ℝ] ℝ) (hL : Continuous L)
    (v : ℝ → E) {T : ℝ} (hT : 0 ≤ T) (hv : IntervalIntegrable v volume 0 T)
    (hLv : IntervalIntegrable (fun r => L r (v r)) volume 0 T)
    (tag : ℝ → ℝ → ℝ) (htag : ∀ a b, a ≤ b → tag a b ∈ Icc a b) :
    Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, L (tag (grid T n i) (grid T n (i + 1)))
      (∫ r in grid T n i..grid T n (i + 1), v r)) atTop
      (𝓝 (∫ r in (0 : ℝ)..T, L r (v r))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let V := ∫ r in (0 : ℝ)..T, ‖v r‖
  have hV : 0 ≤ V := intervalIntegral.integral_nonneg hT (fun _ _ => norm_nonneg _)
  let η := ε / (V + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hL.continuousOn) η hη
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (tendsto_const_div_atTop_nhds_zero_nat T).eventually (gt_mem_nhds hδ)] with n hn hmesh
  let a := grid T n
  have hm := grid_mono hT n
  have hb (i : ℕ) : a i ≤ a (i + 1) := hm (Nat.le_succ i)
  have hsub (i : ℕ) (hi : i < n) : uIcc (a i) (a (i + 1)) ⊆ uIcc 0 T :=
    grid_subinterval hT hn.ne' hi
  have hx (i : ℕ) (hi : i < n) : IntervalIntegrable v volume (a i) (a (i + 1)) :=
    hv.mono_set (hsub i hi)
  have hy (i : ℕ) (hi : i < n) : IntervalIntegrable (fun r => L r (v r)) volume
      (a i) (a (i + 1)) := hLv.mono_set (hsub i hi)
  have hs : (∑ i ∈ Finset.range n, ∫ r in a i..a (i + 1), L r (v r)) =
      ∫ r in (0 : ℝ)..T, L r (v r) := by
    rw [intervalIntegral.sum_integral_adjacent_intervals hy]
    rw [show a 0 = 0 from grid_zero T n, show a n = T from grid_top T hn.ne']
  have hsV : (∑ i ∈ Finset.range n, ∫ r in a i..a (i + 1), η * ‖v r‖) = η * V := by
    rw [intervalIntegral.sum_integral_adjacent_intervals
      (fun i hi => (hx i hi).norm.const_mul _), show a 0 = 0 from grid_zero T n,
      show a n = T from grid_top T hn.ne', intervalIntegral.integral_const_mul]
  have hstep (i : ℕ) (hi : i < n) :
      ‖L (tag (a i) (a (i + 1))) (∫ r in a i..a (i + 1), v r) -
        (∫ r in a i..a (i + 1), L r (v r))‖ ≤ ∫ r in a i..a (i + 1), η * ‖v r‖ := by
    let s := tag (a i) (a (i + 1))
    have hsym := (L s).intervalIntegral_comp_comm (hx i hi)
    have hLs : IntervalIntegrable (fun r => L s (v r)) volume (a i) (a (i + 1)) :=
      ⟨(L s).integrable_comp (hx i hi).1, (L s).integrable_comp (hx i hi).2⟩
    change ‖L s (∫ r in a i..a (i + 1), v r) -
      (∫ r in a i..a (i + 1), L r (v r))‖ ≤ _
    rw [← hsym, ← intervalIntegral.integral_sub hLs (hy i hi)]
    apply intervalIntegral.norm_integral_le_of_norm_le (hb i) _ ((hx i hi).norm.const_mul _)
    refine ae_of_all _ fun r hr => ?_
    have hs' : s ∈ Icc (a i) (a (i + 1)) := htag _ _ (hb i)
    have hsub' : Icc (a i) (a (i + 1)) ⊆ Icc 0 T := by
      simpa only [uIcc_of_le (hb i), uIcc_of_le hT] using hsub i hi
    have hr' : r ∈ Icc (a i) (a (i + 1)) := Ioc_subset_Icc_self hr
    have hdist : dist s r < δ := by
      rw [Real.dist_eq, abs_lt]
      rw [← show a (i + 1) - a i = T / n from grid_diff T n i] at hmesh
      exact ⟨by linarith [hs'.1, hr'.2], by linarith [hs'.2, hr'.1]⟩
    calc
      _ = ‖(L s - L r) (v r)‖ := by rw [sub_apply]
      _ ≤ ‖L s - L r‖ * ‖v r‖ := (L s - L r).le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        simpa only [dist_eq_norm] using (hmod s (hsub' hs') r (hsub' hr') hdist).le)
        (norm_nonneg _)
  have hηV : η * V < ε := by
    dsimp [η]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < V + 1)]
    nlinarith only [hε]
  rw [dist_eq_norm, ← hs, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans_lt ?_
  calc
    _ ≤ ∑ i ∈ Finset.range n, ∫ r in a i..a (i + 1), η * ‖v r‖ :=
      Finset.sum_le_sum fun i hi => hstep i (Finset.mem_range.mp hi)
    _ < ε := hsV.trans_lt hηV

end UniformGrid

section TaylorSums

/-- The end value minus the start value on one grid cell.

Source: derived here. -/
noncomputable def stepDelta {E : Type*} [Sub E] (X : ℝ → E) (T : ℝ) (n i : ℕ) : E :=
  X (grid T n (i + 1)) - X (grid T n i)

private lemma eventually_grid_delta_lt {E : Type*} [NormedAddCommGroup E] {X : ℝ → E}
    (hX : Continuous X) {T : ℝ} (hT : 0 ≤ T) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ i < N j, ‖stepDelta X T (N j) i‖ < ε := by
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hX.continuousOn) ε hε
  filter_upwards [hN.eventually (eventually_gt_atTop (0 : ℕ)),
    ((tendsto_const_div_atTop_nhds_zero_nat T).comp hN).eventually (gt_mem_nhds hδ)]
    with j hj hmesh i hi
  rw [stepDelta, ← dist_eq_norm]
  apply hmod _ (grid_mem hT hj.ne' hi) _ (grid_mem hT hj.ne' hi.le)
  rw [Real.dist_eq, grid_diff, abs_of_nonneg (by positivity)]
  exact hmesh

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private lemma step_delta_decomp {T : ℝ} (hT : 0 ≤ T) {X W V : ℝ → E}
    (hX : ∀ r ∈ Icc 0 T, X r = X 0 + (W r - W 0) + V r) {n i : ℕ}
    (hn : n ≠ 0) (hi : i < n) :
    X (grid T n (i + 1)) = X (grid T n i) + stepDelta W T n i + stepDelta V T n i := by
  have hu := hX _ (grid_mem hT hn hi.le)
  have hv := hX _ (grid_mem hT hn hi)
  rw [hu, hv, stepDelta, stepDelta]
  abel

private lemma drift_step_error {θ : E → ℝ} (hθ : ContDiff ℝ 2 θ) (x b v : E)
    {η H : ℝ} (H0 : 0 ≤ H)
    (hH : ∀ z, ‖iteratedFDeriv ℝ 2 θ z‖ ≤ H)
    (hD : ‖fderiv ℝ θ (x + b) - fderiv ℝ θ x‖ ≤ η) (hv : ‖v‖ ≤ η) :
    |θ (x + b + v) - θ (x + b) - fderiv ℝ θ x v| ≤ (1 + H / 2) * η * ‖v‖ := by
  obtain ⟨u, _, hu⟩ := second_order_line hθ (x + b) v
  let A := iteratedFDeriv ℝ 2 θ (x + b + u • v)
  have hA : |A ![v,v]| ≤ H * ‖v‖ ^ 2 := by
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ‖A‖ * ∏ i : Fin 2, ‖(![v,v] : Fin 2 → E) i‖ := A.le_opNorm _
      _ = ‖A‖ * ‖v‖ ^ 2 := by simp [Fin.prod_univ_two, pow_two]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hH _) (sq_nonneg _)
  let D := fderiv ℝ θ (x + b) - fderiv ℝ θ x
  have hDv : |D v| ≤ η * ‖v‖ := by
    rw [← Real.norm_eq_abs]
    exact (D.le_opNorm _).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
  have he : θ (x + b + v) - θ (x + b) - fderiv ℝ θ x v = (1 / 2) * A ![v,v] + D v := by
    simp only [A, D, sub_apply]
    linarith only [hu]
  rw [he]
  calc
    _ ≤ (1 / 2) * |A ![v,v]| + |D v| := by
      simpa only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] using
        abs_add_le ((1 / 2 : ℝ) * A ![v,v]) (D v)
    _ ≤ (1 / 2) * (H * ‖v‖ ^ 2) + η * ‖v‖ :=
      add_le_add (mul_le_mul_of_nonneg_left hA (by norm_num)) hDv
    _ ≤ (1 + H / 2) * η * ‖v‖ := by
      have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv H0) (norm_nonneg v)
      nlinarith only [hp]

/-- The Taylor sum uses only noise increments in the quadratic term, and both drift and noise
in the linear term. Bounded noise quadratic sums and bounded drift variation suffice. -/
private lemma tendsto_weighted_grid_taylor_error {θ : E → ℝ} (hθ : ContDiff ℝ 2 θ)
    (hs : HasCompactSupport θ) {T : ℝ} (hT : 0 ≤ T) {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) {X W V : ℝ → E} (hW : Continuous W) (hV : Continuous V)
    (hX : ∀ r ∈ Icc 0 T, X r = X 0 + (W r - W 0) + V r) (A : ℝ → ℝ)
    (hA : ∀ r ∈ Icc 0 T, |A r| ≤ 1) {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hQ : ∀ j, ∑ i ∈ Finset.range (N j), ‖stepDelta W T (N j) i‖ ^ 2 ≤ M)
    (hVar : ∀ j, ∑ i ∈ Finset.range (N j), ‖stepDelta V T (N j) i‖ ≤ L) :
    Tendsto (fun j => ∑ i ∈ Finset.range (N j),
      let p := X (grid T (N j) i)
      let b := stepDelta W T (N j) i
      let v := stepDelta V T (N j) i
      A (grid T (N j) i) * (θ (X (grid T (N j) (i + 1))) - θ p -
        (fderiv ℝ θ p (b + v) + (1 / 2) * iteratedFDeriv ℝ 2 θ p ![b,b]))) atTop (𝓝 0) := by
  have hcH : Continuous (iteratedFDeriv ℝ 2 θ) := hθ.continuous_iteratedFDeriv (by norm_num)
  have hcD : Continuous (fderiv ℝ θ) := hθ.continuous_fderiv (by norm_num)
  have hsH : HasCompactSupport (iteratedFDeriv ℝ 2 θ) := hs.iteratedFDeriv 2 (𝕜 := ℝ)
  have hsD : HasCompactSupport (fderiv ℝ θ) := hs.fderiv (𝕜 := ℝ)
  obtain ⟨H, hH⟩ := hcH.bounded_above_of_compact_support hsH
  have H0 : 0 ≤ H := (norm_nonneg _).trans (hH 0)
  let B := M / 2 + (1 + H / 2) * L
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε / (B + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  obtain ⟨δH, hδH, hmodH⟩ := Metric.uniformContinuous_iff.mp
    (hsH.uniformContinuous_of_continuous hcH) η hη
  obtain ⟨δD, hδD, hmodD⟩ := Metric.uniformContinuous_iff.mp
    (hsD.uniformContinuous_of_continuous hcD) η hη
  filter_upwards [hN.eventually (eventually_gt_atTop (0 : ℕ)),
    eventually_grid_delta_lt hW hT hN hδH, eventually_grid_delta_lt hW hT hN hδD,
    eventually_grid_delta_lt hV hT hN hη] with j hj hjH hjD hjV
  let n := N j
  let e (i : ℕ) : ℝ :=
    let p := X (grid T n i)
    let b := stepDelta W T n i
    let v := stepDelta V T n i
    θ (X (grid T n (i + 1))) - θ p -
      (fderiv ℝ θ p (b + v) + (1 / 2) * iteratedFDeriv ℝ 2 θ p ![b,b])
  have he (i : ℕ) (hi : i < n) :
      |e i| ≤ η / 2 * ‖stepDelta W T n i‖ ^ 2 +
        ((1 + H / 2) * η) * ‖stepDelta V T n i‖ := by
    let p := X (grid T n i)
    let b := stepDelta W T n i
    let v := stepDelta V T n i
    have hnoise := second_order_line_error hθ p b (ε := η) (fun u hu => by
      have hdu : dist (p + u • b) p < δH := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hu.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hu.2.le).trans_lt (hjH i hi)
      simpa only [dist_eq_norm] using (hmodH hdu).le)
    have hder : ‖fderiv ℝ θ (p + b) - fderiv ℝ θ p‖ ≤ η := by
      have hd : dist (p + b) p < δD := by
        rw [dist_eq_norm, add_sub_cancel_left]
        exact hjD i hi
      simpa only [dist_eq_norm] using (hmodD hd).le
    have hdrift := drift_step_error hθ p b v H0 hH hder (hjV i hi).le
    have hsplit : e i = (θ (p+b) - θ p -
        (fderiv ℝ θ p b + (1 / 2) * iteratedFDeriv ℝ 2 θ p ![b,b])) +
        (θ (p+b+v) - θ (p+b) - fderiv ℝ θ p v) := by
      dsimp only [e]
      rw [step_delta_decomp hT hX hj.ne' hi, map_add]
      simp only [p, b, v]
      ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add hnoise hdrift)
  have hweighted (i : ℕ) (hi : i ∈ Finset.range n) :
      |A (grid T n i) * e i| ≤ η / 2 * ‖stepDelta W T n i‖ ^ 2 +
        ((1 + H / 2) * η) * ‖stepDelta V T n i‖ := by
    have hi' := Finset.mem_range.mp hi
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right (hA _ (grid_mem hT hj.ne' hi'.le)) (abs_nonneg _)).trans ?_
    rw [one_mul]
    exact he i hi'
  have hsmall : η * B < ε := by
    dsimp only [η]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < B + 1)]
    nlinarith only [hε]
  change dist (∑ i ∈ Finset.range n, A (grid T n i) * e i) 0 < ε
  rw [Real.dist_eq, sub_zero]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ((Finset.sum_le_sum hweighted).trans_lt ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  calc
    _ ≤ η / 2 * M + ((1 + H / 2) * η) * L :=
      add_le_add (mul_le_mul_of_nonneg_left (hQ j) (by positivity))
        (mul_le_mul_of_nonneg_left (hVar j) (by positivity))
    _ = η * B := by dsimp only [B]; ring
    _ < ε := hsmall

end TaylorSums

section WeightedExpansion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The primitive anchored at zero, using the interval integral.

Source: derived here. -/
noncomputable def primitive (v : ℝ → E) (t : ℝ) : E :=
  ∫ r in (0 : ℝ)..t, v r

omit [CompleteSpace E] in
private lemma primitive_step (v : ℝ → E) (hv : ∀ a b, IntervalIntegrable v volume a b)
    (T : ℝ) (n i : ℕ) :
    stepDelta (primitive v) T n i = ∫ r in grid T n i..grid T n (i + 1), v r :=
  intervalIntegral.integral_interval_sub_left (hv 0 _) (hv 0 _)

omit [CompleteSpace E] in
private lemma primitive_grid_variation_le (v : ℝ → E)
    (hv : ∀ a b, IntervalIntegrable v volume a b) {T : ℝ} (hT : 0 ≤ T) (n : ℕ) :
    (∑ i ∈ Finset.range n, ‖stepDelta (primitive v) T n i‖) ≤ ∫ r in (0 : ℝ)..T, ‖v r‖ := by
  by_cases hn : n = 0
  · simpa [hn] using intervalIntegral.integral_nonneg hT (fun r _ => norm_nonneg (v r))
  calc
    _ ≤ ∑ i ∈ Finset.range n, ∫ r in grid T n i..grid T n (i + 1), ‖v r‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [primitive_step v hv]
      exact intervalIntegral.norm_integral_le_integral_norm (grid_mono hT n (Nat.le_succ i))
    _ = _ := by
      rw [intervalIntegral.sum_integral_adjacent_intervals (fun i _ => (hv _ _).norm),
        grid_zero, grid_top T hn]

/-- The weighted first-derivative sum against the increments of `W`.

Source: derived here. -/
noncomputable def linearNoise (θ : E → ℝ) (X W : ℝ → E) (A : ℝ → ℝ)
    (T : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, A (grid T n i) * fderiv ℝ θ (X (grid T n i)) (stepDelta W T n i)

/-- The weighted Hessian sum against pairs of increments of `W`.

Source: derived here. -/
noncomputable def quadraticNoise (θ : E → ℝ) (X W : ℝ → E) (A : ℝ → ℝ)
    (T : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, A (grid T n i) * (1 / 2) *
    iteratedFDeriv ℝ 2 θ (X (grid T n i)) ![stepDelta W T n i,stepDelta W T n i]

/-- Pathwise partition expansion with a continuous noise path and an absolutely continuous
spatial drift and weight. This isolates the two noise sums without a stochastic integral.

Source: derived here. -/
lemma tendsto_weighted_grid_remainder {θ : E → ℝ} (hθ : ContDiff ℝ 2 θ)
    (hs : HasCompactSupport θ) {T : ℝ} (hT : 0 ≤ T) {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) {X W : ℝ → E} (hX : Continuous X) (hW : Continuous W)
    {A : ℝ → ℝ} (hA : Continuous A) (hAb : ∀ r ∈ Icc 0 T, |A r| ≤ 1)
    {f : ℝ → E} (hf : ∀ a b, IntervalIntegrable f volume a b)
    {k : ℝ → ℝ} (hk : ∀ a b, IntervalIntegrable k volume a b)
    (hXeq : ∀ r ∈ Icc 0 T, X r = X 0 + (W r - W 0) + primitive f r)
    (hAeq : ∀ r ∈ Icc 0 T, A r = A 0 + primitive k r)
    (hDf : IntervalIntegrable (fun r => A r * fderiv ℝ θ (X r) (f r)) volume 0 T)
    (hθk : IntervalIntegrable (fun r => θ (X r) * k r) volume 0 T)
    {M : ℝ} (hM : 0 ≤ M)
    (hQ : ∀ j, ∑ i ∈ Finset.range (N j), ‖stepDelta W T (N j) i‖ ^ 2 ≤ M) :
    Tendsto (fun j => A T * θ (X T) - A 0 * θ (X 0) -
      (linearNoise θ X W A T (N j) + quadraticNoise θ X W A T (N j))) atTop
      (𝓝 ((∫ r in (0 : ℝ)..T, A r * fderiv ℝ θ (X r) (f r)) +
        ∫ r in (0 : ℝ)..T, θ (X r) * k r)) := by
  let V := primitive f
  have hV : Continuous V := intervalIntegral.continuous_primitive hf 0
  have hVar : 0 ≤ ∫ r in (0 : ℝ)..T, ‖f r‖ :=
    intervalIntegral.integral_nonneg hT (fun _ _ => norm_nonneg _)
  have herr := tendsto_weighted_grid_taylor_error hθ hs hT hN hW hV hXeq A hAb
    hM hVar hQ (fun j => primitive_grid_variation_le f hf hT (N j))
  let D (r : ℝ) := A r • fderiv ℝ θ (X r)
  have hD : Continuous D := hA.smul ((hθ.continuous_fderiv (by norm_num)).comp hX)
  have hDlim := (tendsto_integral_grid_apply D hD f hT
    (hf 0 T) (by simpa only [D, smul_apply, smul_eq_mul] using hDf)
    (fun a _ => a) (fun _ _ hab => left_mem_Icc.mpr hab)).comp hN
  let K (r : ℝ) := θ (X r) • ContinuousLinearMap.id ℝ ℝ
  have hK : Continuous K := (hθ.continuous.comp hX).smul continuous_const
  have hKlim := (tendsto_integral_grid_apply K hK k hT
    (hk 0 T) (by simpa only [K, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul] using hθk) (fun _ b => b) (fun _ _ hab => right_mem_Icc.mpr hab)).comp hN
  have hlim := (herr.add hDlim).add hKlim
  simp only [D, K, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    zero_add, Function.comp_apply] at hlim
  refine hlim.congr' ?_
  filter_upwards [hN.eventually (eventually_gt_atTop (0 : ℕ))] with j hj
  let n := N j
  let Y (i : ℕ) := A (grid T n i) * θ (X (grid T n i))
  have hY : (∑ i ∈ Finset.range n, (Y (i + 1) - Y i)) = A T * θ (X T) - A 0 * θ (X 0) := by
    rw [Finset.sum_range_sub]
    have hn : n ≠ 0 := hj.ne'
    simp only [Y, grid_zero, grid_top T hn]
  have hKA (i : ℕ) (hi : i < n) :
      (∫ r in grid T n i..grid T n (i + 1), k r) = A (grid T n (i + 1)) - A (grid T n i) := by
    rw [hAeq _ (grid_mem hT hj.ne' hi), hAeq _ (grid_mem hT hj.ne' hi.le)]
    rw [add_sub_add_left_eq_sub]
    exact (primitive_step k hk T n i).symm
  change ((∑ i ∈ Finset.range n,
    A (grid T n i) * (θ (X (grid T n (i + 1))) - θ (X (grid T n i)) -
        (fderiv ℝ θ (X (grid T n i)) (stepDelta W T n i + stepDelta V T n i) +
          (1 / 2) * iteratedFDeriv ℝ 2 θ (X (grid T n i))
            ![stepDelta W T n i,stepDelta W T n i]))) +
    (∑ i ∈ Finset.range n, A (grid T n i) * fderiv ℝ θ (X (grid T n i))
      (∫ r in grid T n i..grid T n (i + 1), f r))) +
    (∑ i ∈ Finset.range n, θ (X (grid T n (i + 1))) *
      (∫ r in grid T n i..grid T n (i + 1), k r)) = _
  rw [← hY, linearNoise, quadraticNoise, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hKA i (Finset.mem_range.mp hi), ← primitive_step f hf, map_add]
  dsimp only [Y, V]
  ring

end WeightedExpansion

end MetaMathlibExt.Probability.SDE.UniformPartition
