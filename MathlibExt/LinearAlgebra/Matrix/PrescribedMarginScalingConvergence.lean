/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.PrescribedMarginScaling
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Scaling a nonnegative rectangular matrix to prescribed positive margins

The log-scaling objective attains its minimum on the linear space of log-products
on the positive support. Each normalization minimizes one block of the objective.
In log coordinates a complete cycle is nonexpansive for the sup distance. Its
objective strictly decreases off its fixed points, giving convergence of the actual
accumulated factors, even when the support is disconnected.
-/

open Finset Filter Set Real
open scoped Topology

namespace SinkhornMargins

noncomputable section

private def gap (x : ℝ) := exp x - x - 1

private lemma gap_nonneg (x : ℝ) : 0 ≤ gap x := by unfold gap; linarith [add_one_le_exp x]

private lemma gap_zero {x : ℝ} (h : gap x = 0) : x = 0 := by
  by_contra hn; unfold gap at h; linarith [add_one_lt_exp hn]

private lemma abs_le_gap (x : ℝ) : |x| ≤ gap x + 1 := by
  unfold gap; apply abs_le.mpr; constructor
  · linarith [exp_pos x]
  · have h := add_one_le_exp (x - log 2)
    rw [exp_sub, exp_log (by norm_num : (0 : ℝ) < 2)] at h
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

-- Each support entry confines its own log-product. Restricting to the linear range
-- removes the unbounded freedom to add a row constant and subtract a column constant.
private lemma support_min {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    (S : E →ₗ[ℝ] (ι → ℝ)) (d h : ι → ℝ) (hd : ∀ i, 0 < d i) :
    ∃ w : E, ∀ v : E, (∑ i, d i * gap (S w i - h i)) ≤ ∑ i, d i * gap (S v i - h i) := by
  classical
  let F (z : ι → ℝ) := ∑ i, d i * gap (z i - h i)
  have hF : Continuous F := by unfold F gap; fun_prop
  let K : Set (ι → ℝ) := (LinearMap.range S : Set (ι → ℝ)) ∩ {z | F z ≤ F 0}
  have hK : IsClosed K :=
    S.range.isClosed_of_finiteDimensional.inter (isClosed_le hF continuous_const)
  let rad i := F 0 / d i + 1
  have hbox : K ⊆ Icc (fun i => h i - rad i) (fun i => h i + rad i) := by
    intro z hz
    have hb i : |z i - h i| ≤ rad i := by
      have hl : d i * gap (z i - h i) ≤ F z := single_le_sum
        (fun j _ => mul_nonneg (hd j).le (gap_nonneg (z j - h j))) (mem_univ i)
      have : gap (z i - h i) ≤ F 0 / d i := (le_div_iff₀ (hd i)).mpr (by
        rw [mul_comm]; exact hl.trans hz.2)
      exact (abs_le_gap _).trans (by dsimp [rad]; linarith)
    exact ⟨fun i => by linarith [(abs_le.mp (hb i)).1],
      fun i => by linarith [(abs_le.mp (hb i)).2]⟩
  have h0 : (0 : ι → ℝ) ∈ K := ⟨S.range.zero_mem, show F 0 ≤ F 0 from le_rfl⟩
  obtain ⟨z, hz, hmin⟩ := (isCompact_Icc.of_isClosed_subset hK hbox).exists_isMinOn
    ⟨0, h0⟩ hF.continuousOn
  obtain ⟨w, hw⟩ := hz.1
  refine ⟨w, fun v => ?_⟩; change F (S w) ≤ F (S v); rw [hw]
  by_cases hv : F (S v) ≤ F 0
  · exact isMinOn_iff.mp hmin _ ⟨⟨v, rfl⟩, hv⟩
  · exact hz.2.trans (le_of_not_ge hv)

variable {m n : ℕ}

private def cost (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) (c : Fin n → ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * exp (u i + v j) - ∑ i, r i * u i - ∑ j, c j * v j

private def supportSum (A : Matrix (Fin m) (Fin n) ℝ) :
    ((Fin m → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] ({e : Fin m × Fin n // 0 < A e.1 e.2} → ℝ) where
  toFun w e := w.1 e.1.1 + w.2 e.1.2
  map_add' w z := by ext; simp; ring
  map_smul' t w := by ext; simp [mul_add]

private lemma cost_min {A B : Matrix (Fin m) (Fin n) ℝ} {r : Fin m → ℝ} {c : Fin n → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (hs : ∀ i j, 0 < B i j ↔ 0 < A i j) (hmarg : HasMargins B r c) :
    ∃ u v, ∀ u' v', cost A r c u v ≤ cost A r c u' v' := by
  classical
  let d (e : Fin m × Fin n) := B e.1 e.2
  let h (e : Fin m × Fin n) := log (B e.1 e.2 / A e.1 e.2)
  let S := supportSum A
  obtain ⟨w, hw⟩ := support_min S (fun e => d e) (fun e => h e)
    (fun e => (hs ..).mpr e.property)
  have hentry (u : Fin m → ℝ) (v : Fin n → ℝ) (e : Fin m × Fin n) :
      d e * gap (u e.1 + v e.2 - h e) = A e.1 e.2 * exp (u e.1 + v e.2) -
        B e.1 e.2 * u e.1 - B e.1 e.2 * v e.2 + B e.1 e.2 * (h e - 1) := by
    by_cases he : 0 < A e.1 e.2
    · have hb := (hs ..).mpr he; unfold d gap h
      rw [exp_sub, exp_log (div_pos hb he)]; field_simp; ring
    · have hAz := le_antisymm (le_of_not_gt he) (hA ..)
      have hBz := le_antisymm (le_of_not_gt (fun h => he ((hs ..).mp h))) (hB ..)
      simp [d, hAz, hBz]
  have hsum (u : Fin m → ℝ) (v : Fin n → ℝ) :
      (∑ e : {e : Fin m × Fin n // 0 < A e.1 e.2}, d e * gap (S (u, v) e - h e)) =
      cost A r c u v + ∑ i, ∑ j, B i j * (h (i, j) - 1) := by
    let f (e : Fin m × Fin n) := d e * gap (u e.1 + v e.2 - h e)
    have he : (∑ e : {e : Fin m × Fin n // 0 < A e.1 e.2}, f e) = ∑ e, f e := by
      rw [← sum_subtype (univ.filter fun e : Fin m × Fin n => 0 < A e.1 e.2) (by simp) f]
      apply sum_subset (filter_subset _ _); intro e _ hn
      have hz : B e.1 e.2 = 0 := by
        apply le_antisymm _ (hB ..); apply le_of_not_gt; intro hb
        exact hn (mem_filter.mpr ⟨mem_univ _, (hs ..).mp hb⟩)
      simp [f, d, hz]
    change (∑ e : {e : Fin m × Fin n // 0 < A e.1 e.2}, f e) = _
    rw [he, Fintype.sum_prod_type]
    simp only [f, hentry, sum_add_distrib, sum_sub_distrib, cost]
    have hr i := congrFun hmarg.1 i
    have hc j := congrFun hmarg.2 j
    have hrow : (∑ i, ∑ j, B i j * u i) = ∑ i, r i * u i := by
      apply sum_congr rfl; intro i _; rw [← sum_mul]; exact congrArg (· * u i) (hr i)
    have hcol : (∑ i, ∑ j, B i j * v j) = ∑ j, c j * v j := by
      rw [sum_comm]; apply sum_congr rfl; intro j _; rw [← sum_mul]; exact congrArg (· * v j) (hc j)
    rw [hrow, hcol]
  refine ⟨w.1, w.2, fun u v => ?_⟩
  have hh := hw (u, v); rw [hsum w.1 w.2, hsum u v] at hh; exact le_of_add_le_add_right hh

private def den (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) (i : Fin m) :=
  ∑ j, A i j * exp (v j)

private def opt (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) (v : Fin n → ℝ) (i : Fin m) :=
  log (r i / den A v i)

private def HasRows (A : Matrix (Fin m) (Fin n) ℝ) := ∀ i, ∃ j, 0 < A i j

private lemma den_pos {A : Matrix (Fin m) (Fin n) ℝ} (hA : ∀ i j, 0 ≤ A i j) (h : HasRows A)
    (v : Fin n → ℝ) (i : Fin m) : 0 < den A v i := by
  obtain ⟨j, hj⟩ := h i
  exact sum_pos' (fun k _ => mul_nonneg (hA ..) (exp_pos _).le)
    ⟨j, mem_univ j, mul_pos hj (exp_pos _)⟩

private lemma exp_opt {A : Matrix (Fin m) (Fin n) ℝ} {r : Fin m → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (h : HasRows A) (hr : ∀ i, 0 < r i) (v : Fin n → ℝ) (i : Fin m) :
    exp (opt A r v i) = r i / den A v i := exp_log (div_pos (hr i) (den_pos hA h v i))

private lemma cost_rows (A : Matrix (Fin m) (Fin n) ℝ) (r c u v) :
    cost A r c u v = (∑ i, (den A v i * exp (u i) - r i * u i)) - ∑ j, c j * v j := by
  simp only [cost, den, sum_sub_distrib, sum_mul, exp_add]; congr 2
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring

private lemma cost_swap (A : Matrix (Fin m) (Fin n) ℝ) (r c u v) :
    cost A r c u v = cost A.transpose c r v u := by
  unfold cost; rw [sum_comm]; simp only [Matrix.transpose_apply, add_comm (v _)]; ring

private lemma row_gap {A : Matrix (Fin m) (Fin n) ℝ} {r : Fin m → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (h : HasRows A) (hr : ∀ i, 0 < r i) (c u v) :
    cost A r c u v - cost A r c (opt A r v) v = ∑ i, r i * gap (u i - opt A r v i) := by
  rw [cost_rows, cost_rows, sub_sub_sub_cancel_right, ← sum_sub_distrib]
  apply sum_congr rfl; intro i _; rw [gap, exp_sub, exp_opt hA h hr]
  field_simp [(hr i).ne', (den_pos hA h v i).ne']; ring

private lemma row_min {A : Matrix (Fin m) (Fin n) ℝ} {r : Fin m → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (h : HasRows A) (hr : ∀ i, 0 < r i) (c u v) :
    cost A r c (opt A r v) v ≤ cost A r c u v := by
  rw [← sub_nonneg, row_gap hA h hr]
  exact sum_nonneg fun i _ => mul_nonneg (hr i).le (gap_nonneg _)

private lemma row_eq {A : Matrix (Fin m) (Fin n) ℝ} {r : Fin m → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (h : HasRows A) (hr : ∀ i, 0 < r i) (c u v)
    (he : cost A r c u v = cost A r c (opt A r v) v) : u = opt A r v := by
  have hz := row_gap hA h hr c u v
  rw [he, sub_self, eq_comm] at hz
  have hz' := (sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hr i).le
    (gap_nonneg (u i - opt A r v i)))).mp hz
  funext i; exact sub_eq_zero.mp <| gap_zero <| (mul_eq_zero.mp (hz' i (mem_univ i))).resolve_left
    (hr i).ne'

private lemma hasRows_of_pos_totals {A : Matrix (Fin m) (Fin n) ℝ} (h : ∀ i, 0 < rowTotals A i) :
    HasRows A := by
  intro i; by_contra! hn
  exact (not_le_of_gt (h i)) (sum_nonpos fun j _ => hn j)

private lemma opt_antitone {A : Matrix (Fin m) (Fin n) ℝ} {r : Fin m → ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (h : HasRows A) (hr : ∀ i, 0 < r i) : Antitone (opt A r) := by
  intro v w hv i; apply log_le_log (div_pos (hr i) (den_pos hA h w i))
  apply div_le_div_of_nonneg_left (hr i).le (den_pos hA h v i)
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hv j)) (hA ..)

private lemma opt_shift {A : Matrix (Fin m) (Fin n) ℝ} {r : Fin m → ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (h : HasRows A) (hr : ∀ i, 0 < r i) (v : Fin n → ℝ) (t : ℝ) :
    opt A r (fun j => v j + t) = fun i => opt A r v i - t := by
  funext i
  have hd : den A (fun j => v j + t) i = den A v i * exp t := by
    simp [den, exp_add, sum_mul, mul_assoc]
  rw [opt, hd, ← div_div, log_div (div_pos (hr _) (den_pos hA h _ _)).ne' (exp_pos _).ne', log_exp]
  rfl

private lemma opt_dist [Nonempty (Fin m)] [Nonempty (Fin n)]
    {A : Matrix (Fin m) (Fin n) ℝ} {r : Fin m → ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (h : HasRows A) (hr : ∀ i, 0 < r i) (v w : Fin n → ℝ) :
    dist (opt A r v) (opt A r w) ≤ dist v w := by
  let t := dist v w
  have hv j := (dist_pi_le_iff' (f := v) (g := w)).1 le_rfl j
  have hb j : |v j - w j| ≤ t := hv j
  have h₁ : v ≤ fun j => w j + t := fun j => by linarith [(abs_le.mp (hb j)).2]
  have h₂ : (fun j => w j + -t) ≤ v := fun j => by linarith [(abs_le.mp (hb j)).1]
  have hl := opt_antitone hA h hr h₁
  have hu := opt_antitone hA h hr h₂
  rw [opt_shift hA h hr] at hl hu
  apply dist_pi_le_iff'.2; intro i; rw [Real.dist_eq, abs_le]
  constructor <;> linarith [hl i, hu i]

-- An orbit is confined by any fixed point. A strictly decreasing objective away from
-- fixed points forces each subsequential limit to be fixed; nonexpansion then forces
-- the entire orbit to converge to that same limit.
private lemma orbit_converges {X : Type*} [MetricSpace X] [ProperSpace X]
    (F : X → X) (J : X → ℝ) (hJ : Continuous J) (hF : ∀ x y, dist (F x) (F y) ≤ dist x y)
    (hdec : ∀ x, J (F x) ≤ J x) (heq : ∀ x, J (F x) = J x → F x = x)
    {q : X} (hq : F q = q) (x : ℕ → X) (hx : ∀ k, x (k + 1) = F (x k)) :
    ∃ z, F z = z ∧ Tendsto x atTop (𝓝 z) := by
  have hcont : Continuous F := (LipschitzWith.of_dist_le_mul (K := 1)
    (fun a b => by simpa using hF a b)).continuous
  have hdist (p : X) (hp : F p = p) : Antitone (fun k => dist (x k) p) :=
    antitone_nat_of_succ_le fun k => by simpa only [hx, hp] using hF (x k) p
  have hball k : x k ∈ Metric.closedBall q (dist (x 0) q) := hdist q hq (Nat.zero_le k)
  obtain ⟨z, _, φ, hm, hz⟩ := (isCompact_closedBall q _).tendsto_subseq hball
  have hanti : Antitone (J ∘ x) := antitone_nat_of_succ_le fun k => by
    simpa only [Function.comp_apply, hx] using hdec (x k)
  have hj : Tendsto (J ∘ x) atTop (𝓝 (J z)) :=
    (tendsto_iff_tendsto_subseq_of_antitone hanti hm.tendsto_atTop).2
      (hJ.continuousAt.tendsto.comp hz)
  have hj' := hj.comp ((tendsto_add_atTop_nat 1).comp hm.tendsto_atTop)
  have hh := (hJ.comp hcont).continuousAt.tendsto.comp hz
  have he : J (F z) = J z := tendsto_nhds_unique hh (by simpa [Function.comp_def, hx] using hj')
  have hfix := heq z he
  refine ⟨z, hfix, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  apply (tendsto_iff_tendsto_subseq_of_antitone (hdist z hfix) hm.tendsto_atTop).2
  simpa only [Function.comp_def, dist_self] using hz.dist (tendsto_const_nhds (x := z))

private lemma scaled_row_exp (A : Matrix (Fin m) (Fin n) ℝ) (u v) (i : Fin m) :
    rowTotals (scaledTable (exp ∘ u) A (exp ∘ v)) i = exp (u i) * den A v i := by
  simp [rowTotals, scaledTable, den, mul_sum, mul_assoc]

private lemma scaled_col_exp (A : Matrix (Fin m) (Fin n) ℝ) (u v) (j : Fin n) :
    colTotals (scaledTable (exp ∘ u) A (exp ∘ v)) j = exp (v j) * den A.transpose u j := by
  simp [colTotals, scaledTable, den, mul_sum, mul_comm, mul_assoc]

private lemma cycle_factors {A : Matrix (Fin m) (Fin n) ℝ} {r c}
    (hA : ∀ i j, 0 ≤ A i j) (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j)
    (hR : HasRows A) (hC : HasRows A.transpose) (k : ℕ) (u v)
    (hu : (marginScalingFactors A r c k).1 = exp ∘ u)
    (hv : (marginScalingFactors A r c k).2 = exp ∘ v) :
    (marginScalingFactors A r c (k + 1)).1 = exp ∘ opt A r v ∧
    (marginScalingFactors A r c (k + 1)).2 = exp ∘ opt A.transpose c (opt A r v) := by
  let B := scaledTable (exp ∘ u) A (exp ∘ v)
  have hT i : rowTotals B i = exp (u i) * den A v i := scaled_row_exp ..
  have ha i : r i / rowTotals B i * exp (u i) = exp (opt A r v i) := by
    rw [hT, exp_opt hA hR hr]; field_simp
  have hB : scaleRows B r = scaledTable (exp ∘ opt A r v) A (exp ∘ v) := by
    ext i j
    change r i / rowTotals B i * (exp (u i) * A i j * exp (v j)) = exp (opt A r v i) * _ * _
    rw [← ha]; simp only [Function.comp_apply]; ring
  simp only [marginScalingFactors, hu, hv]; constructor
  · funext i; exact ha i
  · funext j
    change c j / colTotals (scaleRows B r) j * exp (v j) = exp _
    rw [hB, scaled_col_exp, exp_opt (A := A.transpose) (fun j i => hA i j) hC hc]; field_simp

private lemma feasible_converges [Nonempty (Fin m)] [Nonempty (Fin n)]
    {A : Matrix (Fin m) (Fin n) ℝ} {r c}
    (hA : ∀ i j, 0 ≤ A i j) (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j)
    (hf : HasSameSupportMargins A r c) : MarginScalingConverges A r c := by
  classical
  have hAt : ∀ j i, 0 ≤ A.transpose j i := fun j i => hA i j
  have hR := hasRows_of_pos_totals (hf.totals_pos hA hr hc).1
  have hC : HasRows A.transpose := hasRows_of_pos_totals (hf.totals_pos hA hr hc).2
  let R := opt A r
  let C := opt A.transpose c
  let F := C ∘ R
  have hRd := opt_dist hA hR hr
  have hCd := opt_dist hAt hC hc
  have hRc : Continuous R := (LipschitzWith.of_dist_le_mul (K := 1)
    (fun v w => by simpa using hRd v w)).continuous
  have hFd (v w) : dist (F v) (F w) ≤ dist v w := (hCd (R v) (R w)).trans (hRd v w)
  have hrow (u v) : cost A r c (R v) v ≤ cost A r c u v := row_min hA hR hr c u v
  have hcol (u v) : cost A r c u (C u) ≤ cost A r c u v := by
    rw [cost_swap A r c u (C u), cost_swap A r c u v]; exact row_min hAt hC hc r v u
  have hcoEq (u v) (he : cost A r c u v = cost A r c u (C u)) : v = C u := by
    rw [cost_swap A r c u v, cost_swap A r c u (C u)] at he
    exact row_eq hAt hC hc r v u he
  obtain ⟨B, hB, hs, hmarg⟩ := hf
  obtain ⟨u₀, v₀, hmin⟩ := cost_min hA hB hs hmarg
  have hu₀ : u₀ = R v₀ := row_eq hA hR hr c u₀ v₀ (le_antisymm (hmin ..) (hrow ..))
  have hv₀ : F v₀ = v₀ := by
    change C (R v₀) = v₀; rw [← hu₀]; exact (hcoEq u₀ v₀ (le_antisymm (hmin ..) (hcol ..))).symm
  let J v := cost A r c (R v) v
  have hJ : Continuous J := by unfold J cost; fun_prop
  have hdec v : J (F v) ≤ J v := (hrow (R v) (F v)).trans (hcol (R v) v)
  have hstr v (he : J (F v) = J v) : F v = v := by
    apply (hcoEq (R v) v _).symm
    have hl : J (F v) ≤ cost A r c (R v) (F v) := hrow ..
    rw [he] at hl; exact le_antisymm hl (hcol ..)
  let v : ℕ → Fin n → ℝ := fun k => F^[k] 0
  have hstep k : v (k + 1) = F (v k) := Function.iterate_succ_apply' ..
  obtain ⟨z, -, hz⟩ := orbit_converges F J hJ hFd hdec hstr hv₀ v hstep
  let u : ℕ → Fin m → ℝ := fun k => match k with | 0 => 0 | l + 1 => R (v l)
  have hfactors k : (marginScalingFactors A r c k).1 = exp ∘ u k ∧
      (marginScalingFactors A r c k).2 = exp ∘ v k := by
    induction k with
    | zero => simp [u, v, marginScalingFactors, Function.comp_def]
    | succ k ih => rw [hstep]; exact cycle_factors hA hr hc hR hC k (u k) (v k) ih.1 ih.2
  have hu : Tendsto u atTop (𝓝 (R z)) := by
    rw [← tendsto_add_atTop_iff_nat 1]; exact hRc.continuousAt.tendsto.comp hz
  have hexp {k : ℕ} : Continuous (fun v : Fin k → ℝ => exp ∘ v) := by
    apply continuous_pi; intro i; exact continuous_exp.comp (continuous_apply i)
  have hrowL : Tendsto (fun k => (marginScalingFactors A r c k).1) atTop (𝓝 (exp ∘ R z)) := by
    simp_rw [(hfactors _).1]; exact hexp.continuousAt.tendsto.comp hu
  have hcolL : Tendsto (fun k => (marginScalingFactors A r c k).2) atTop (𝓝 (exp ∘ z)) := by
    simp_rw [(hfactors _).2]; exact hexp.continuousAt.tendsto.comp hz
  refine ⟨(show HasSameSupportMargins A r c from ⟨B, hB, hs, hmarg⟩).marginScalingDefined hA hr hc,
    scaledTable (exp ∘ R z) A (exp ∘ z), exp ∘ R z, exp ∘ z, fun _ => exp_pos _,
    fun _ => exp_pos _, ?_, hrowL, hcolL⟩
  apply tendsto_pi_nhds.mpr; intro i; apply tendsto_pi_nhds.mpr; intro j
  exact ((tendsto_pi_nhds.mp hrowL i).mul_const (A i j)).mul (tendsto_pi_nhds.mp hcolL j)

private lemma scaling_of_converges {A : Matrix (Fin m) (Fin n) ℝ} {r c}
    (h : MarginScalingConverges A r c) : HasPositiveMarginScaling A r c := by
  classical
  obtain ⟨hdef, B, a, b, ha, hb, hT, hrow, hcol⟩ := h
  have hTab : B = scaledTable a A b := by
    apply tendsto_nhds_unique hT; apply tendsto_pi_nhds.mpr; intro i
    apply tendsto_pi_nhds.mpr; intro j
    exact ((tendsto_pi_nhds.mp hrow i).mul_const (A i j)).mul (tendsto_pi_nhds.mp hcol j)
  subst B; refine ⟨a, b, ha, hb,?_,?_⟩
  · funext i
    have hrr : Tendsto (fun k => rowTotals (marginScalingTable A r c k) i) atTop
        (𝓝 (rowTotals (scaledTable a A b) i)) := tendsto_finsetSum _ fun j _ =>
      tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hT i) j
    have hleft := ((tendsto_pi_nhds.mp hrow i).comp (tendsto_add_atTop_nat 1)).mul hrr
    have hright := (tendsto_pi_nhds.mp hrow i).const_mul (r i)
    have he k : (marginScalingFactors A r c (k + 1)).1 i *
        rowTotals (marginScalingTable A r c k) i =
        r i * (marginScalingFactors A r c k).1 i := by
      change (_ / rowTotals (marginScalingTable A r c k) i * _) * _ = _
      field_simp [((hdef k).1 i).ne']
    have heq : a i * rowTotals (scaledTable a A b) i = r i * a i :=
      tendsto_nhds_unique (hleft.congr he) hright
    exact mul_left_cancel₀ (ha i).ne' (heq.trans (mul_comm ..))
  · funext j
    have hh : Tendsto (fun k => colTotals (marginScalingTable A r c k) j) atTop
        (𝓝 (colTotals (scaledTable a A b) j)) := tendsto_finsetSum _ fun i _ =>
      tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hT i) j
    apply tendsto_nhds_unique (hh.comp (tendsto_add_atTop_nat 1))
    exact tendsto_const_nhds.congr fun k =>
      (congrFun (colTotals_marginScalingTable_succ hdef k) j).symm

/-- Let $A$ be a real $m \times n$ matrix with nonnegative entries, with $m,n\ge 1$. Let the
row and column targets $r$ and $c$ be strictly positive. The following are equivalent:

1. Positive diagonal matrices $D_1,D_2$ exist such that $D_1 A D_2$ has margins $r,c$.
2. A nonnegative matrix with the same locations of positive entries as $A$ has margins $r,c$.
3. The iteration starting at $A$ that normalizes to $r$ by rows and then to $c$ by columns is
   defined at every step. The scaled matrices converge, and the accumulated row and column
   factors converge to strictly positive factors.

Whenever these conditions hold, $\sum_i r_i=\sum_j c_j$. Convergence of the scaled matrices
alone does not suffice: the triangular kernel with rows $(1,1)$ and $(0,1)$ and unit targets
converges to the identity, which loses one of its positive entries. The square case with a
strictly positive kernel and unit targets is Sinkhorn's scaling theorem.

Source: M. Idel, *A review of matrix scaling and Sinkhorn's normal form for matrices and positive
maps*, arXiv:1609.06349v1, Theorem 4.1, items 1, 2 and 5, p. 24. -/
public theorem prescribedMarginScaling_tfae
    {A : Matrix (Fin m) (Fin n) ℝ} {r : Fin m → ℝ} {c : Fin n → ℝ}
    (hm : 0 < m) (hn : 0 < n) (hA : ∀ i j, 0 ≤ A i j)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) :
    List.TFAE [HasPositiveMarginScaling A r c, HasSameSupportMargins A r c,
      MarginScalingConverges A r c] ∧ (HasSameSupportMargins A r c → ∑ i, r i = ∑ j, c j) := by
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨?_, fun h => h.sum_eq⟩
  tfae_have 1 → 2 := fun h => h.hasSameSupportMargins hA
  tfae_have 2 → 3 := feasible_converges hA hr hc
  tfae_have 3 → 1 := scaling_of_converges
  tfae_finish

end

end SinkhornMargins
