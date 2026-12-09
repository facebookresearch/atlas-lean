/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Order.Filter.Extr
public import MathlibExt.Combinatorics.Optimization.MaxCutRelaxation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Goemans–Williamson relaxation of MAX-DICUT

The objectives below formalize program (P″) of Goemans and Williamson, *J. ACM* 42(6)
(1995), §7.3, pp. 1138–1140. Weights are nonnegative and indexed by ordered pairs; a zero
weight represents an absent arc. `none : Option V` is the common reference index, not a
vertex of the input digraph. The feasible matrices are exactly the unit-diagonal positive
semidefinite matrices already used for MAX CUT, now indexed by `Option V`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Optimization.GoemansWilliamson.MaxDiCut

open Finset
open scoped NNReal

/-- Unweighted contribution of one arc in (P″), given the reference–tail, reference–head
and tail–head inner products, respectively. This is not a probability for arbitrary
feasible vectors. -/
noncomputable def arcScore (refTail refHead tailHead : ℝ) : ℝ :=
  (1 + refTail - refHead - tailHead) / 4

variable {V : Type*} [Fintype V]

/-- The weight of arcs directed from `S` to its complement. Both directions of a pair
have independent weights, and a loop never crosses the cut. -/
noncomputable def cutWeight (w : V → V → ℝ≥0) (S : Finset V) : ℝ := by
  classical
  exact ∑ i, ∑ j, if i ∈ S ∧ j ∉ S then (w i j : ℝ) else 0

/-- Objective to maximize over `GoemansWilliamson.SDPFeasible` matrices on `Option V`.
The single row indexed by `none` supplies the reference terms for every arc. -/
noncomputable def sdpObjective (w : V → V → ℝ≥0) (Y : Matrix (Option V) (Option V) ℝ) : ℝ :=
  ∑ i, ∑ j, (w i j : ℝ) * arcScore (Y none (some i)) (Y none (some j)) (Y (some i) (some j))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Vector form of (P″): maximize the objective with each vector, including `v none`,
of norm one. The objective itself is defined on all vector families. -/
noncomputable def vectorObjective (w : V → V → ℝ≥0) (v : Option V → E) : ℝ :=
  sdpObjective w (Matrix.gram ℝ v)

/-- The vector objective is the ordered arc sum of the three-inner-product expression. -/
theorem vectorObjective_eq_sum (w : V → V → ℝ≥0) (v : Option V → E) :
    vectorObjective w v = ∑ i, ∑ j, (w i j : ℝ) *
      arcScore (inner ℝ (v none) (v (some i))) (inner ℝ (v none) (v (some j)))
        (inner ℝ (v (some i)) (v (some j))) := by
  simp only [vectorObjective, sdpObjective, Matrix.gram_apply]

/-- Every unit vector family for (P″) supplies a feasible matrix with the same objective. -/
theorem sdpFeasible_gram (w : V → V → ℝ≥0) {v : Option V → E} (hv : ∀ i, ‖v i‖ = 1) :
    GoemansWilliamson.SDPFeasible (Matrix.gram ℝ v) ∧
      sdpObjective w (Matrix.gram ℝ v) = vectorObjective w v := by
  refine ⟨⟨Matrix.posSemidef_gram ℝ v, fun i => ?_⟩, rfl⟩
  rw [Matrix.gram_apply, real_inner_self_eq_norm_sq, hv i, one_pow]

/-- Conversely, each feasible matrix is realized by unit vectors in a real Euclidean space,
with no change to the objective. -/
theorem exists_unit_vectors_of_sdpFeasible (w : V → V → ℝ≥0)
    {Y : Matrix (Option V) (Option V) ℝ} (hY : GoemansWilliamson.SDPFeasible Y) :
    ∃ m : ℕ, ∃ v : Option V → EuclideanSpace ℝ (Fin m),
      (∀ i, ‖v i‖ = 1) ∧ Matrix.gram ℝ v = Y ∧ vectorObjective w v = sdpObjective w Y := by
  obtain ⟨m, v, hunit, hgram⟩ := GoemansWilliamson.exists_gram_eq_of_sdpFeasible hY
  exact ⟨m, v, hunit, hgram, by rw [vectorObjective, hgram]⟩

/-- For signs in `{−1, 1}`, the quadratic objective counts exactly those arcs whose tail
agrees with the reference sign and whose head disagrees. This works for either reference sign. -/
theorem sdpObjective_sign_eq_cutWeight (w : V → V → ℝ≥0) (y : Option V → ℝ)
    (S : Finset V) (hy : ∀ k, y k = 1 ∨ y k = -1)
    (hS : ∀ i, i ∈ S ↔ y (some i) = y none) :
    sdpObjective w (fun i j => y i * y j) = cutWeight w S := by
  classical
  unfold sdpObjective cutWeight
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rcases hy none with hr | hr <;> rcases hy (some i) with hi | hi <;>
    rcases hy (some j) with hj | hj <;> simp [arcScore, hS, hr, hi, hj] <;> norm_num

/-- The half-open angle interval used to define the MAX-DICUT constant β. The upper endpoint
is excluded because it makes the denominator of `betaRatio` zero. -/
noncomputable def betaDomain : Set ℝ := Set.Ico 0 (Real.arccos (-(1 / 3 : ℝ)))

/-- The function minimized in the definition of β in §7.3 of Goemans–Williamson. -/
noncomputable def betaRatio (θ : ℝ) : ℝ :=
  (2 / Real.pi) * (2 * Real.pi - 3 * θ) / (1 + 3 * Real.cos θ)

/-- The infimum of `betaRatio` on `betaDomain`. Its attainment and strict numerical lower bound
are separate mathematical claims. -/
noncomputable def beta : ℝ := sInf (betaRatio '' betaDomain)

/-! ### Certified Taylor bounds and monotonicity for `betaRatio` -/

open Real

private theorem le_of_hasDerivAt_le_zero {f g f' g' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (h0 : f 0 ≤ g 0) (hd : ∀ x, 0 ≤ x → f' x ≤ g' x) {x : ℝ} (hx : 0 ≤ x) : f x ≤ g x := by
  have hmono : MonotoneOn (fun t => g t - f t) (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (f' := fun t => g' t - f' t)
    · exact (continuous_iff_continuousAt.2 fun t =>
        ((hg t).sub (hf t)).continuousAt).continuousOn
    · intro t _
      exact ((hg t).sub (hf t)).hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact sub_nonneg.2 (hd t (le_of_lt ht))
  have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  simp only at this
  linarith

private noncomputable def cosTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ)

private noncomputable def sinTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)

private theorem cosTaylor_zero (n : ℕ) (hn : 1 ≤ n) : cosTaylor n 0 = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [cosTaylor, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h

private theorem sinTaylor_zero (n : ℕ) : sinTaylor n 0 = 0 := by
  unfold sinTaylor
  refine Finset.sum_eq_zero fun k _ => ?_
  simp

private theorem hasDerivAt_sinTaylor (n : ℕ) (x : ℝ) :
    HasDerivAt (sinTaylor n) (cosTaylor n x) x := by
  unfold sinTaylor cosTaylor
  have h := HasDerivAt.fun_sum (u := Finset.range n) fun k _ =>
    (((hasDerivAt_pow (2 * k + 1) x).const_mul ((-1 : ℝ) ^ k)).div_const
      (((2 * k + 1).factorial : ℝ)))
  convert h using 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hfac : (((2 * k + 1).factorial : ℝ)) = ((2 * k + 1 : ℕ) : ℝ) * ((2 * k).factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hfac]
  simp only [Nat.add_sub_cancel]
  field_simp [hne]

private theorem hasDerivAt_cosTaylor_succ (n : ℕ) (x : ℝ) :
    HasDerivAt (cosTaylor (n + 1)) (-sinTaylor n x) x := by
  have hsplit : cosTaylor (n + 1) =
      fun t => 1 + ∑ k ∈ Finset.range n,
        (-1 : ℝ) ^ (k + 1) * t ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ) := by
    funext t
    rw [cosTaylor, Finset.sum_range_succ']
    simp [add_comm]
  rw [hsplit]
  have hsum := HasDerivAt.fun_sum (u := Finset.range n) fun k _ =>
    (((hasDerivAt_pow (2 * (k + 1)) x).const_mul ((-1 : ℝ) ^ (k + 1))).div_const
      (((2 * (k + 1)).factorial : ℝ)))
  have h := hsum.const_add (1 : ℝ)
  convert h using 1
  rw [sinTaylor, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have hfac : (((2 * (k + 1)).factorial : ℝ)) =
      ((2 * (k + 1) : ℕ) : ℝ) * ((2 * k + 1).factorial : ℝ) := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
  have hne : ((2 * (k + 1) : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hsub, hfac, pow_succ]
  field_simp [hne]
  ring

private theorem trig_taylor_bounds : ∀ k : ℕ, ∀ {x : ℝ}, 0 ≤ x →
    cos x ≤ cosTaylor (2 * k + 1) x ∧
    sin x ≤ sinTaylor (2 * k + 1) x ∧
    cosTaylor (2 * k + 2) x ≤ cos x ∧
    sinTaylor (2 * k + 2) x ≤ sin x := by
  intro k
  induction k with
  | zero =>
    intro x hx
    have hc1 : ∀ t, 0 ≤ t → cos t ≤ cosTaylor 1 t := fun t _ => by
      simpa [cosTaylor] using cos_le_one t
    have hs1 : ∀ t, 0 ≤ t → sin t ≤ sinTaylor 1 t := fun t ht =>
      le_of_hasDerivAt_le_zero hasDerivAt_sin (hasDerivAt_sinTaylor 1)
        (by simp [sinTaylor_zero]) (fun u hu => hc1 u hu) ht
    have hc2 : ∀ t, 0 ≤ t → cosTaylor 2 t ≤ cos t := fun t ht =>
      le_of_hasDerivAt_le_zero (hasDerivAt_cosTaylor_succ 1) hasDerivAt_cos
        (by simp [cosTaylor_zero 2 (by decide)]) (fun u hu => by linarith [hs1 u hu]) ht
    have hs2 : ∀ t, 0 ≤ t → sinTaylor 2 t ≤ sin t := fun t ht =>
      le_of_hasDerivAt_le_zero (hasDerivAt_sinTaylor 2) hasDerivAt_sin
        (by simp [sinTaylor_zero]) (fun u hu => hc2 u hu) ht
    exact ⟨hc1 x hx, hs1 x hx, hc2 x hx, hs2 x hx⟩
  | succ k ih =>
    intro x hx
    have hc_odd : ∀ t, 0 ≤ t → cos t ≤ cosTaylor (2 * (k + 1) + 1) t := fun t ht =>
      le_of_hasDerivAt_le_zero hasDerivAt_cos (hasDerivAt_cosTaylor_succ (2 * k + 2))
        (by rw [cos_zero, cosTaylor_zero _ (by omega)])
        (fun u hu => by linarith [(ih hu).2.2.2]) ht
    have hs_odd : ∀ t, 0 ≤ t → sin t ≤ sinTaylor (2 * (k + 1) + 1) t := fun t ht =>
      le_of_hasDerivAt_le_zero hasDerivAt_sin (hasDerivAt_sinTaylor (2 * (k + 1) + 1))
        (by simp [sinTaylor_zero]) (fun u hu => hc_odd u hu) ht
    have hc_even : ∀ t, 0 ≤ t → cosTaylor (2 * (k + 1) + 2) t ≤ cos t := fun t ht =>
      le_of_hasDerivAt_le_zero (hasDerivAt_cosTaylor_succ (2 * (k + 1) + 1)) hasDerivAt_cos
        (by simp [cosTaylor_zero (2 * (k + 1) + 2) (by omega)])
        (fun u hu => by linarith [hs_odd u hu]) ht
    have hs_even : ∀ t, 0 ≤ t → sinTaylor (2 * (k + 1) + 2) t ≤ sin t := fun t ht =>
      le_of_hasDerivAt_le_zero (hasDerivAt_sinTaylor (2 * (k + 1) + 2)) hasDerivAt_sin
        (by simp [sinTaylor_zero]) (fun u hu => hc_even u hu) ht
    exact ⟨hc_odd x hx, hs_odd x hx, hc_even x hx, hs_even x hx⟩

private noncomputable def betaDerivNum (θ : ℝ) : ℝ :=
  (2 * π - 3 * θ) * sin θ - (1 + 3 * cos θ)

private theorem hasDerivAt_betaDerivNum (θ : ℝ) :
    HasDerivAt betaDerivNum ((2 * π - 3 * θ) * cos θ) θ := by
  have h1 : HasDerivAt (fun t => 2 * π - 3 * t) (-3) θ := by
    have := ((hasDerivAt_id' θ).const_mul (3 : ℝ)).const_sub (2 * π)
    convert this using 1
    ring
  have h2 : HasDerivAt (fun t => (2 * π - 3 * t) * sin t)
      ((-3) * sin θ + (2 * π - 3 * θ) * cos θ) θ :=
    h1.mul (hasDerivAt_sin θ)
  have h3 : HasDerivAt (fun t => 1 + 3 * cos t) (-(3 * sin θ)) θ := by
    have := ((hasDerivAt_cos θ).const_mul (3 : ℝ)).const_add (1 : ℝ)
    convert this using 1
    ring
  have hsub : HasDerivAt betaDerivNum
      ((-3) * sin θ + (2 * π - 3 * θ) * cos θ - -(3 * sin θ)) θ := h2.sub h3
  convert hsub using 1
  ring

private theorem pi_div_two_lt_arccos_neg_third : π / 2 < arccos (-(1 / 3 : ℝ)) := by
  rw [← arccos_zero]
  exact arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)

private theorem arccos_neg_third_lt_two_pi_div_three : arccos (-(1 / 3 : ℝ)) < 2 * π / 3 := by
  have hcos : cos (2 * π / 3) = -(1 / 2 : ℝ) := by
    rw [show (2 * π / 3 : ℝ) = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
  have harc : arccos (-(1 / 2 : ℝ)) = 2 * π / 3 := by
    rw [← hcos, arccos_cos (by linarith [pi_pos]) (by linarith [pi_pos])]
  rw [← harc]
  exact arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)

private theorem one_add_three_cos_pos {θ : ℝ} (hθ : θ ∈ betaDomain) : 0 < 1 + 3 * cos θ := by
  have hlt : cos (arccos (-(1 / 3 : ℝ))) < cos θ :=
    cos_lt_cos_of_nonneg_of_le_pi hθ.1 (arccos_le_pi _) hθ.2
  rw [cos_arccos (by norm_num) (by norm_num)] at hlt
  linarith

private theorem hasDerivAt_betaRatio {θ : ℝ} (hθ : θ ∈ betaDomain) :
    HasDerivAt betaRatio ((6 / π) * betaDerivNum θ / (1 + 3 * cos θ) ^ 2) θ := by
  have hden : 1 + 3 * cos θ ≠ 0 := (one_add_three_cos_pos hθ).ne'
  have hnum : HasDerivAt (fun t => (2 / π) * (2 * π - 3 * t)) ((2 / π) * (-3)) θ := by
    have := ((hasDerivAt_id' θ).const_mul (3 : ℝ)).const_sub (2 * π)
    convert this.const_mul (2 / π) using 1
    ring
  have hden' : HasDerivAt (fun t => 1 + 3 * cos t) (-(3 * sin θ)) θ := by
    have := ((hasDerivAt_cos θ).const_mul (3 : ℝ)).const_add (1 : ℝ)
    convert this using 1
    ring
  have hq : HasDerivAt betaRatio
      (((2 / π) * (-3) * (1 + 3 * cos θ) - (2 / π) * (2 * π - 3 * θ) * (-(3 * sin θ))) /
        (1 + 3 * cos θ) ^ 2) θ :=
    hnum.div hden' hden
  convert hq using 1
  unfold betaDerivNum
  ring

private theorem exists_beta_minimizer :
    ∃ θstar : ℝ, θstar ∈ Set.Ioo 0 (π / 2) ∧ betaDerivNum θstar = 0 ∧
      (∀ θ ∈ betaDomain, betaRatio θstar ≤ betaRatio θ) ∧
      betaRatio θstar = 2 / (π * sin θstar) := by
  have hpi := pi_pos
  have hα_lo := pi_div_two_lt_arccos_neg_third
  have hα_hi := arccos_neg_third_lt_two_pi_div_three
  have hmono : StrictMonoOn betaDerivNum (Set.Icc 0 (π / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (π / 2)) ?_ ?_
    · exact (continuous_iff_continuousAt.2 fun t =>
        (hasDerivAt_betaDerivNum t).continuousAt).continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hasDerivAt_betaDerivNum t).deriv]
      exact mul_pos (by linarith [ht.2]) (cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩)
  have h0 : betaDerivNum 0 < 0 := by
    unfold betaDerivNum
    rw [sin_zero, cos_zero]
    norm_num
  have hhalf : 0 < betaDerivNum (π / 2) := by
    unfold betaDerivNum
    rw [sin_pi_div_two, cos_pi_div_two]
    linarith [pi_gt_three]
  have hcont : ContinuousOn betaDerivNum (Set.Icc 0 (π / 2)) :=
    (continuous_iff_continuousAt.2 fun t =>
      (hasDerivAt_betaDerivNum t).continuousAt).continuousOn
  obtain ⟨θstar, hθ_mem, hθ_zero⟩ := intermediate_value_Icc (by linarith) hcont ⟨h0.le, hhalf.le⟩
  have hθ_pos : 0 < θstar := lt_of_le_of_ne hθ_mem.1 fun h => by
    rw [← h] at hθ_zero
    linarith
  have hθ_lt : θstar < π / 2 := lt_of_le_of_ne hθ_mem.2 fun h => by
    rw [h] at hθ_zero
    linarith
  have hanti_right : AntitoneOn betaDerivNum (Set.Icc (π / 2) (arccos (-(1 / 3 : ℝ)))) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => (2 * π - 3 * t) * cos t)
      (convex_Icc _ _) ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.2 fun t =>
        (hasDerivAt_betaDerivNum t).continuousAt).continuousOn
    · intro t _
      exact (hasDerivAt_betaDerivNum t).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hcos : cos t ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le ht.1.le
        (by linarith [ht.2, arccos_le_pi (-(1 / 3 : ℝ)), hpi])
      have hlin : 0 ≤ 2 * π - 3 * t := by linarith [ht.2]
      exact mul_nonpos_of_nonneg_of_nonpos hlin hcos
  have hα_pos : 0 < betaDerivNum (arccos (-(1 / 3 : ℝ))) := by
    unfold betaDerivNum
    rw [cos_arccos (by norm_num) (by norm_num)]
    have hsin : 0 < sin (arccos (-(1 / 3 : ℝ))) :=
      sin_pos_of_pos_of_lt_pi (by linarith)
        (arccos_lt_pi.2 (by norm_num))
    have hlin : 0 < 2 * π - 3 * arccos (-(1 / 3 : ℝ)) := by linarith
    nlinarith
  have hleft_anti : AntitoneOn betaRatio (Set.Icc 0 θstar) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun t => (6 / π) * betaDerivNum t / (1 + 3 * cos t) ^ 2) (convex_Icc _ _) ?_ ?_ ?_
    · intro t ht
      exact (hasDerivAt_betaRatio ⟨ht.1, ht.2.trans_lt (hθ_lt.trans hα_lo)⟩).continuousAt
        |>.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hasDerivAt_betaRatio ⟨ht.1.le, ht.2.trans (hθ_lt.trans hα_lo)⟩).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hle : betaDerivNum t ≤ 0 := by
        rw [← hθ_zero]
        exact (hmono ⟨ht.1.le, ht.2.le.trans hθ_mem.2⟩ hθ_mem ht.2).le
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hle) (sq_nonneg _)
  have hright_mono : MonotoneOn betaRatio (Set.Ico θstar (arccos (-(1 / 3 : ℝ)))) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun t => (6 / π) * betaDerivNum t / (1 + 3 * cos t) ^ 2) (convex_Ico _ _) ?_ ?_ ?_
    · intro t ht
      exact (hasDerivAt_betaRatio ⟨hθ_mem.1.trans ht.1, ht.2⟩).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      exact (hasDerivAt_betaRatio ⟨hθ_mem.1.trans ht.1.le, ht.2⟩).hasDerivWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      have hge : 0 ≤ betaDerivNum t := by
        rcases le_or_gt t (π / 2) with hle | hgt
        · rw [← hθ_zero]
          exact (hmono hθ_mem ⟨hθ_mem.1.trans ht.1.le, hle⟩ ht.1).le
        · exact hα_pos.le.trans (hanti_right ⟨hgt.le, ht.2.le⟩ ⟨hα_lo.le, le_rfl⟩ ht.2.le)
      exact div_nonneg (mul_nonneg (by positivity) hge) (sq_nonneg _)
  refine ⟨θstar, ⟨hθ_pos, hθ_lt⟩, hθ_zero, ?_, ?_⟩
  · intro θ hθ
    rcases le_or_gt θ θstar with hle | hgt
    · exact hleft_anti ⟨hθ.1, hle⟩ ⟨hθ_mem.1, le_rfl⟩ hle
    · exact hright_mono ⟨le_rfl, hθ_lt.trans hα_lo⟩ ⟨hgt.le, hθ.2⟩ hgt.le
  · have hden_eq : 1 + 3 * cos θstar = (2 * π - 3 * θstar) * sin θstar := by
      unfold betaDerivNum at hθ_zero
      linarith
    have hlin : 2 * π - 3 * θstar ≠ 0 := by linarith
    have hsin : sin θstar ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ_pos (by linarith)).ne'
    unfold betaRatio
    rw [hden_eq]
    field_simp [hlin, hsin, hpi.ne']

/-- The infimum defining β is attained on the half-open angle interval, and β is strictly
larger than `0.79607` (Goemans–Williamson, §7.3, pp. 1138–1139). -/
theorem isLeast_beta_and_lt :
    IsLeast (betaRatio '' betaDomain) beta ∧ (0.79607 : ℝ) < beta := by
  obtain ⟨θstar, hθ_ioo, hθ_zero, hmin, hval⟩ := exists_beta_minimizer
  have hθ_dom : θstar ∈ betaDomain := ⟨hθ_ioo.1.le, hθ_ioo.2.trans pi_div_two_lt_arccos_neg_third⟩
  have hleast_star : IsLeast (betaRatio '' betaDomain) (betaRatio θstar) := by
    refine ⟨⟨θstar, hθ_dom, rfl⟩, ?_⟩
    rintro _ ⟨θ, hθ, rfl⟩
    exact hmin θ hθ
  have hbeta_eq : beta = betaRatio θstar := hleast_star.csInf_eq
  refine ⟨hbeta_eq ▸ hleast_star, ?_⟩
  rw [hbeta_eq, hval]
  -- Certify `θstar < x₀ := 1158501 / 1250000` using degree 11–13 Taylor bounds.
  set x₀ : ℝ := 1158501 / 1250000 with hx₀_def
  have hx₀_nn : (0 : ℝ) ≤ x₀ := by norm_num [hx₀_def]
  have hπlo := pi_gt_d20
  have hπhi := pi_lt_d20
  have hx₀_lt_half : x₀ < π / 2 := by linarith [show x₀ = 1158501 / 1250000 from rfl]
  have hslo : (0.79970325137 : ℝ) ≤ sin x₀ := by
    have h := (trig_taylor_bounds 2 hx₀_nn).2.2.2
    have heval : (0.79970325137 : ℝ) ≤ sinTaylor 6 x₀ := by
      simp only [sinTaylor, Finset.sum_range_succ, Finset.sum_range_zero, hx₀_def]
      norm_num [Nat.factorial]
    exact heval.trans h
  have hshi : sin x₀ ≤ (0.79970325144 : ℝ) := by
    have h := (trig_taylor_bounds 3 hx₀_nn).2.1
    have heval : sinTaylor 7 x₀ ≤ (0.79970325144 : ℝ) := by
      simp only [sinTaylor, Finset.sum_range_succ, Finset.sum_range_zero, hx₀_def]
      norm_num [Nat.factorial]
    exact h.trans heval
  have hchi : cos x₀ ≤ (0.60039546106 : ℝ) := by
    have h := (trig_taylor_bounds 3 hx₀_nn).1
    have heval : cosTaylor 7 x₀ ≤ (0.60039546106 : ℝ) := by
      simp only [cosTaylor, Finset.sum_range_succ, Finset.sum_range_zero, hx₀_def]
      norm_num [Nat.factorial]
    exact h.trans heval
  have hx₀_pos : 0 < betaDerivNum x₀ := by
    unfold betaDerivNum
    have h1 : (2 * 3.14159265358979 - 3 * x₀) * 0.79970325137 ≤ (2 * π - 3 * x₀) * sin x₀ := by
      apply mul_le_mul (by linarith) hslo (by norm_num) (by norm_num [hx₀_def]; linarith)
    norm_num [hx₀_def] at h1 ⊢
    linarith
  have hmono : StrictMonoOn betaDerivNum (Set.Icc 0 (π / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (π / 2)) ?_ ?_
    · exact (continuous_iff_continuousAt.2 fun t =>
        (hasDerivAt_betaDerivNum t).continuousAt).continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hasDerivAt_betaDerivNum t).deriv]
      exact mul_pos (by linarith [pi_pos, ht.2]) (cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩)
  have hθ_lt_x₀ : θstar < x₀ := by
    by_contra hge
    push Not at hge
    have hle : betaDerivNum x₀ ≤ betaDerivNum θstar :=
      hmono.monotoneOn ⟨hx₀_nn, hx₀_lt_half.le⟩ ⟨hθ_ioo.1.le, hθ_ioo.2.le⟩ hge
    linarith
  have hsin_pos : 0 < sin θstar := sin_pos_of_pos_of_lt_pi hθ_ioo.1 (by linarith [pi_pos, hθ_ioo.2])
  have hsin_lt : sin θstar < sin x₀ :=
    strictMonoOn_sin ⟨by linarith [pi_pos, hθ_ioo.1], hθ_ioo.2.le⟩
      ⟨by linarith [pi_pos, hx₀_nn], hx₀_lt_half.le⟩ hθ_lt_x₀
  have hsin_bd : sin θstar < (0.79970325144 : ℝ) := hsin_lt.trans_le hshi
  rw [lt_div_iff₀ (mul_pos pi_pos hsin_pos)]
  have hprod : π * sin θstar < 3.14159265358980 * 0.79970325144 :=
    mul_lt_mul' (by linarith [hπhi]) hsin_bd hsin_pos.le (by norm_num)
  linarith


/-- A sign arc has score one exactly when its tail agrees with the reference and its
head disagrees (Goemans–Williamson, §7.3). -/
theorem arcScore_sign_eq_one_iff (y0 yi yj : ℝ)
    (h0 : y0 = 1 ∨ y0 = -1) (hi : yi = 1 ∨ yi = -1) (hj : yj = 1 ∨ yj = -1) :
    arcScore (y0 * yi) (y0 * yj) (yi * yj) = 1 ↔ yi = y0 ∧ yj ≠ y0 := by
  rcases h0 with h0 | h0 <;> rcases hi with hi | hi <;> rcases hj with hj | hj <;>
    norm_num [arcScore, h0, hi, hj]

/-- A solution of the MAX-DICUT vector relaxation (P″): maximize `vectorObjective w`
over the unit families `u : Option V → E` in the same space `E`, including the reference
`v none`. The vertex type is finite and
nonnegative weights are indexed by ordered pairs; zero weights encode absent arcs.
For the finite-dimensional program one may take `E = EuclideanSpace ℝ (Fin m)` with
`Fintype.card (Option V) ≤ m`.

Source: M. X. Goemans and D. P. Williamson, "Improved approximation algorithms for
maximum cut and satisfiability problems using semidefinite programming",
*Journal of the ACM* 42(6) (1995), 1115–1145, §7.3, program (P″). -/
def IsRelaxationSolution {V : Type*} [Fintype V] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : V → V → ℝ≥0) (v : Option V → E) : Prop :=
  (∀ k, ‖v k‖ = 1) ∧
    IsMaxOn (vectorObjective w) {u : Option V → E | ∀ k, ‖u k‖ = 1} v

end MathlibExt.Combinatorics.Optimization.GoemansWilliamson.MaxDiCut
