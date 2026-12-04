/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.NNReal.Basic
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

/-! ### Spherical triangle inequality and Goemans–Williamson Lemma 7.3.2 -/

private theorem arccos_inner_le_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    arccos (inner ℝ a c) ≤ arccos (inner ℝ a b) + arccos (inner ℝ b c) := by
  set α := arccos (inner ℝ a b)
  set γ := arccos (inner ℝ b c)
  set δ := arccos (inner ℝ a c)
  rcases le_or_gt π (α + γ) with hge | hlt
  · exact (arccos_le_pi _).trans hge
  · have hα_nn : 0 ≤ α := arccos_nonneg _
    have hγ_nn : 0 ≤ γ := arccos_nonneg _
    have hα_le : α ≤ π := arccos_le_pi _
    have hγ_le : γ ≤ π := arccos_le_pi _
    have hab : |inner ℝ a b| ≤ 1 := by
      have := abs_real_inner_le_norm a b; rwa [ha, hb, one_mul] at this
    have hbc : |inner ℝ b c| ≤ 1 := by
      have := abs_real_inner_le_norm b c; rwa [hb, hc, one_mul] at this
    have hac : |inner ℝ a c| ≤ 1 := by
      have := abs_real_inner_le_norm a c; rwa [ha, hc, one_mul] at this
    have hcα : cos α = inner ℝ a b := cos_arccos (abs_le.1 hab).1 (abs_le.1 hab).2
    have hcγ : cos γ = inner ℝ b c := cos_arccos (abs_le.1 hbc).1 (abs_le.1 hbc).2
    have hcδ : cos δ = inner ℝ a c := cos_arccos (abs_le.1 hac).1 (abs_le.1 hac).2
    have hsinα : 0 ≤ sin α := sin_nonneg_of_nonneg_of_le_pi hα_nn hα_le
    have hsinγ : 0 ≤ sin γ := sin_nonneg_of_nonneg_of_le_pi hγ_nn hγ_le
    let a' : E := a - inner ℝ a b • b
    let c' : E := c - inner ℝ b c • b
    have hbb : inner ℝ b b = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
    have ha'sq : ‖a'‖ ^ 2 = sin α ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [a', inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, ha, hb, one_pow, conj_trivial]
      rw [real_inner_comm a b, ← hcα, sin_sq]
      ring
    have hc'sq : ‖c'‖ ^ 2 = sin γ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [c', inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, hb, hc, one_pow, conj_trivial]
      rw [real_inner_comm b c, ← hcγ, sin_sq]
      ring
    have ha'norm : ‖a'‖ = sin α := by
      have h1 := norm_nonneg a'
      nlinarith [sq_nonneg (‖a'‖ - sin α)]
    have hc'norm : ‖c'‖ = sin γ := by
      have h1 := norm_nonneg c'
      nlinarith [sq_nonneg (‖c'‖ - sin γ)]
    have hcs : -(sin α * sin γ) ≤ inner ℝ a' c' := by
      have h1 := abs_real_inner_le_norm a' c'
      rw [ha'norm, hc'norm] at h1
      exact (abs_le.1 h1).1
    have hinner' : inner ℝ a' c' = inner ℝ a c - inner ℝ a b * inner ℝ b c := by
      simp only [a', c', inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        hbb, conj_trivial, real_inner_comm b a]
      ring
    have hcos_le : cos (α + γ) ≤ cos δ := by
      rw [cos_add, hcα, hcγ, hcδ]
      linarith
    exact (strictAntiOn_cos.le_iff_ge ⟨add_nonneg hα_nn hγ_nn, hlt.le⟩
      ⟨arccos_nonneg _, arccos_le_pi _⟩).mp hcos_le

private theorem beta_le_four_fifths : beta ≤ 4 / 5 := by
  have hpi := pi_pos
  have hmem : π / 3 ∈ betaDomain := by
    refine ⟨by linarith, ?_⟩
    exact (show π / 3 < π / 2 by linarith).trans pi_div_two_lt_arccos_neg_third
  have hratio : betaRatio (π / 3) = 4 / 5 := by
    unfold betaRatio
    rw [cos_pi_div_three]
    field_simp [hpi.ne']
    ring
  rw [← hratio]
  exact isLeast_beta_and_lt.1.2 ⟨π / 3, hmem, rfl⟩

private theorem beta_mul_arcScore_angles_small {θ₁ θ₂ θ₃ : ℝ}
    (h10 : 0 ≤ θ₁) (h20 : 0 ≤ θ₂) (h30 : 0 ≤ θ₃)
    (hle1 : θ₁ ≤ 2.85) (hle2 : θ₂ ≤ 2.85) (hle3 : θ₃ ≤ 2.85) :
    beta * ((1 + cos θ₁ + cos θ₂ + cos θ₃) / 4) ≤ 1 - (θ₁ + θ₂ + θ₃) / (2 * π) := by
  have hpi := pi_pos
  have hβ_lo : (0.79607 : ℝ) < beta := isLeast_beta_and_lt.2
  have hβ_hi : beta ≤ 4 / 5 := beta_le_four_fifths
  obtain ⟨θstar, hθ_ioo, -, hmin, hval⟩ := exists_beta_minimizer
  have hθ_dom : θstar ∈ betaDomain := ⟨hθ_ioo.1.le, hθ_ioo.2.trans pi_div_two_lt_arccos_neg_third⟩
  have hleast_star : IsLeast (betaRatio '' betaDomain) (betaRatio θstar) := by
    refine ⟨⟨θstar, hθ_dom, rfl⟩, ?_⟩
    rintro _ ⟨θ, hθ, rfl⟩
    exact hmin θ hθ
  have hbeta_eq : beta = betaRatio θstar := hleast_star.csInf_eq
  have hbeta_sin : beta = 2 / (π * sin θstar) := hbeta_eq.trans hval
  have hsin_star_pos : 0 < sin θstar :=
    sin_pos_of_pos_of_lt_pi hθ_ioo.1 (by linarith [hθ_ioo.2])
  let g : ℝ → ℝ := fun θ => (beta / 4) * cos θ + θ / (2 * π)
  have hg_deriv : ∀ θ, HasDerivAt g (-(beta / 4) * sin θ + 1 / (2 * π)) θ := fun θ => by
    have h1 := (hasDerivAt_cos θ).const_mul (beta / 4)
    have h2 := (hasDerivAt_id' θ).div_const (2 * π)
    have hadd : HasDerivAt g (beta / 4 * -sin θ + 1 / (2 * π)) θ := h1.add h2
    convert hadd using 1
    ring
  have hg_deriv_eq : ∀ θ, -(beta / 4) * sin θ + 1 / (2 * π) =
      (sin θstar - sin θ) / (2 * π * sin θstar) := fun θ => by
    rw [hbeta_sin]
    field_simp [hpi.ne', hsin_star_pos.ne']
    ring
  have hg_mono1 : MonotoneOn g (Set.Icc 0 θstar) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hg_deriv t).hasDerivWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [hg_deriv_eq]
    have hs : sin t ≤ sin θstar :=
      strictMonoOn_sin.monotoneOn ⟨by linarith [ht.1], ht.2.le.trans hθ_ioo.2.le⟩
        ⟨by linarith [hθ_ioo.1], hθ_ioo.2.le⟩ ht.2.le
    exact div_nonneg (sub_nonneg.2 hs) (by positivity)
  have hg_anti2 : AntitoneOn g (Set.Icc θstar (π - θstar)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hg_deriv t).hasDerivWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [hg_deriv_eq]
    have hs : sin θstar ≤ sin t := by
      rcases le_or_gt t (π / 2) with hlt | hgt
      · exact strictMonoOn_sin.monotoneOn ⟨by linarith [hθ_ioo.1], hθ_ioo.2.le⟩
          ⟨by linarith [ht.1, hθ_ioo.1], hlt⟩ ht.1.le
      · rw [← sin_pi_sub t]
        exact strictMonoOn_sin.monotoneOn ⟨by linarith [hθ_ioo.1], hθ_ioo.2.le⟩
          ⟨by linarith [ht.2, hθ_ioo.1], by linarith⟩ (by linarith [ht.2])
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hs) (by positivity)
  have hg_mono3 : MonotoneOn g (Set.Icc (π - θstar) π) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hg_deriv t).hasDerivWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [hg_deriv_eq]
    have hs : sin t ≤ sin θstar := by
      rw [← sin_pi_sub t]
      exact strictMonoOn_sin.monotoneOn ⟨by linarith [ht.2], by linarith [ht.1, hθ_ioo.2]⟩
        ⟨by linarith [hθ_ioo.1], hθ_ioo.2.le⟩ (by linarith [ht.1])
    exact div_nonneg (sub_nonneg.2 hs) (by positivity)
  have hg_star_sum : beta / 4 + 3 * g θstar = 1 := by
    have hden_pos : 0 < 1 + 3 * cos θstar := one_add_three_cos_pos hθ_dom
    have hratio : beta = (2 / π) * (2 * π - 3 * θstar) / (1 + 3 * cos θstar) := hbeta_eq
    have hmul : beta * (1 + 3 * cos θstar) = (2 / π) * (2 * π - 3 * θstar) := by
      rw [hratio, div_mul_cancel₀ _ hden_pos.ne']
    dsimp only [g]
    field_simp [hpi.ne'] at hmul ⊢
    linarith
  have hg285_le : g (2.85 : ℝ) ≤ g θstar := by
    have hstar_ge : (4 / 15 : ℝ) ≤ g θstar := by linarith
    set u := π - 2.85 with hu_def
    have hu_nn : 0 ≤ u := by linarith [pi_gt_d6]
    have hu_le : u ≤ 0.292 := by linarith [pi_lt_d6]
    have hcos_u : 1 - u ^ 2 / 2 ≤ cos u := by
      have h := (trig_taylor_bounds 0 hu_nn).2.2.1
      simp only [cosTaylor, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
      linarith
    have hcos285 : cos (2.85 : ℝ) ≤ -(1 - 0.292 ^ 2 / 2) := by
      have hc : cos (2.85 : ℝ) = -cos u := by
        rw [show (2.85 : ℝ) = π - u by rw [hu_def]; ring, cos_pi_sub]
      have hu2 : u ^ 2 ≤ 0.292 ^ 2 := by nlinarith
      linarith
    have hterm1 : (beta / 4) * cos (2.85 : ℝ) ≤ (0.79607 / 4) * (-(1 - 0.292 ^ 2 / 2)) := by
      have hneg : -(1 - 0.292 ^ 2 / 2) ≤ (0 : ℝ) := by norm_num
      nlinarith
    have hterm2 : (2.85 : ℝ) / (2 * π) ≤ 2.85 / (2 * 3.14159) := by
      gcongr
      linarith [pi_gt_d6]
    have hnum : (0.79607 / 4 : ℝ) * (-(1 - 0.292 ^ 2 / 2)) + 2.85 / (2 * 3.14159) ≤ 4 / 15 := by
      norm_num
    change (beta / 4) * cos (2.85 : ℝ) + 2.85 / (2 * π) ≤ g θstar
    linarith
  have hg_le : ∀ θ, 0 ≤ θ → θ ≤ 2.85 → g θ ≤ g θstar := by
    intro θ hθ0 hθ285
    rcases le_or_gt θ θstar with h1 | h1
    · exact hg_mono1 ⟨hθ0, h1⟩ ⟨hθ_ioo.1.le, le_rfl⟩ h1
    · rcases le_or_gt θ (π - θstar) with h2 | h2
      · exact hg_anti2 ⟨le_rfl, by linarith [hθ_ioo.2]⟩ ⟨h1.le, h2⟩ h1.le
      · have hle : g θ ≤ g (2.85 : ℝ) :=
          hg_mono3 ⟨h2.le, hθ285.trans (by linarith [pi_gt_d6])⟩
            ⟨h2.le.trans hθ285, by linarith [pi_gt_d6]⟩ hθ285
        exact hle.trans hg285_le
  have h1 := hg_le θ₁ h10 hle1
  have h2 := hg_le θ₂ h20 hle2
  have h3 := hg_le θ₃ h30 hle3
  have hsum_g : beta / 4 + g θ₁ + g θ₂ + g θ₃ ≤ 1 := by linarith
  have hlhs : beta * ((1 + cos θ₁ + cos θ₂ + cos θ₃) / 4) + (θ₁ + θ₂ + θ₃) / (2 * π) =
      beta / 4 + g θ₁ + g θ₂ + g θ₃ := by
    dsimp only [g]
    ring
  linarith

private theorem beta_mul_arcScore_angles_large {θ₁ θ₂ θ₃ : ℝ}
    (h1π : θ₁ ≤ π) (h20 : 0 ≤ θ₂) (h2π : θ₂ ≤ π) (h30 : 0 ≤ θ₃) (h3π : θ₃ ≤ π)
    (hgt285 : (2.85 : ℝ) < θ₁) (htri : θ₁ ≤ θ₂ + θ₃) (hsum : θ₁ + θ₂ + θ₃ ≤ 2 * π) :
    beta * ((1 + cos θ₁ + cos θ₂ + cos θ₃) / 4) ≤ 1 - (θ₁ + θ₂ + θ₃) / (2 * π) := by
  have hpi := pi_pos
  have hβ_pos : (0 : ℝ) < beta := by linarith [isLeast_beta_and_lt.2]
  have hβ_hi : beta ≤ 4 / 5 := beta_le_four_fifths
  set a := π - θ₁ with ha_def
  have ha0 : 0 ≤ a := by linarith
  have ha_le : a ≤ 0.292 := by linarith [pi_lt_d6]
  have hcos1 : cos θ₁ = -cos a := by
    rw [show θ₁ = π - a by rw [ha_def]; ring, cos_pi_sub]
  rcases le_or_gt π (θ₂ + θ₃) with hgeπ | hltπ
  · -- Subcase 2a: `θ₂ + θ₃ ≥ π`.
    set s := θ₂ + θ₃ - π with hs_def
    have hs0 : 0 ≤ s := by linarith
    have hsa : s ≤ a := by linarith
    have hdiff_le : |(θ₂ - θ₃) / 2| ≤ (π - s) / 2 := by
      rw [abs_le]
      constructor <;> linarith
    have hcos_half : sin (s / 2) ≤ cos ((θ₂ - θ₃) / 2) := by
      have heq : cos ((θ₂ - θ₃) / 2) = cos |(θ₂ - θ₃) / 2| := (cos_abs _).symm
      rw [heq, ← cos_pi_div_two_sub, show π / 2 - s / 2 = (π - s) / 2 by ring]
      exact strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, by linarith⟩
        ⟨by linarith [pi_gt_d6], by linarith⟩ hdiff_le
    have hsin_s_nn : 0 ≤ sin (s / 2) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_gt_d6])
    have hcos23 : cos θ₂ + cos θ₃ ≤ -(1 - cos s) := by
      have hadd : cos θ₂ + cos θ₃ = -2 * sin (s / 2) * cos ((θ₂ - θ₃) / 2) := by
        rw [cos_add_cos, show (θ₂ + θ₃) / 2 = s / 2 + π / 2 by rw [hs_def]; ring,
          cos_add_pi_div_two]
        ring
      have hdouble : 1 - cos s = 2 * sin (s / 2) ^ 2 := by
        have h := cos_two_mul' (s / 2)
        rw [show 2 * (s / 2) = s by ring] at h
        linarith [sin_sq_add_cos_sq (s / 2)]
      rw [hadd, hdouble]
      nlinarith
    have hcos_diff : cos s - cos a ≤ 0.292 * (a - s) := by
      have hsub : cos s - cos a = 2 * sin ((a + s) / 2) * sin ((a - s) / 2) := by
        have := cos_sub_cos a s
        have hneg : sin ((a - s) / 2) = -sin ((s - a) / 2) := by
          rw [← sin_neg]; congr 1; ring
        linarith [show (a + s) / 2 = (s + a) / 2 by ring]
      have h1 : sin ((a + s) / 2) ≤ (a + s) / 2 := sin_le (by linarith)
      have h2 : sin ((a - s) / 2) ≤ (a - s) / 2 := sin_le (by linarith)
      have h1_nn : 0 ≤ sin ((a + s) / 2) :=
        sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_gt_d6])
      have h2_nn : 0 ≤ sin ((a - s) / 2) :=
        sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_gt_d6])
      have hprod : sin ((a + s) / 2) * sin ((a - s) / 2) ≤ ((a + s) / 2) * ((a - s) / 2) :=
        mul_le_mul h1 h2 h2_nn (by linarith)
      have hsum_le : a + s ≤ 2 * 0.292 := by linarith
      nlinarith
    have hnum : 1 + cos θ₁ + cos θ₂ + cos θ₃ ≤ 0.292 * (a - s) := by
      rw [hcos1]
      linarith
    have hrhs : 1 - (θ₁ + θ₂ + θ₃) / (2 * π) = (a - s) / (2 * π) := by
      rw [ha_def, hs_def]
      field_simp [hpi.ne']
      ring
    rw [hrhs]
    have hstep1 : beta * ((1 + cos θ₁ + cos θ₂ + cos θ₃) / 4) ≤
        (4 / 5 : ℝ) * (0.292 * (a - s) / 4) := by
      have h1 : beta * ((1 + cos θ₁ + cos θ₂ + cos θ₃) / 4) ≤
          beta * (0.292 * (a - s) / 4) :=
        mul_le_mul_of_nonneg_left (by linarith only [hnum]) hβ_pos.le
      have h2 : beta * (0.292 * (a - s) / 4) ≤ (4 / 5 : ℝ) * (0.292 * (a - s) / 4) :=
        mul_le_mul_of_nonneg_right hβ_hi (by linarith only [hsa])
      exact h1.trans h2
    have hstep2 : (4 / 5 : ℝ) * (0.292 * (a - s) / 4) ≤ (a - s) / (2 * π) := by
      rw [le_div_iff₀ (by positivity)]
      have hπ : 2 * π ≤ 6.3 := by linarith [pi_lt_d6]
      have hcoeff : (4 / 5 : ℝ) * (0.292 / 4) * (2 * π) ≤ 1 := by linarith only [hπ]
      calc (4 / 5 : ℝ) * (0.292 * (a - s) / 4) * (2 * π)
          = ((4 / 5 : ℝ) * (0.292 / 4) * (2 * π)) * (a - s) := by ring
        _ ≤ 1 * (a - s) := mul_le_mul_of_nonneg_right hcoeff (by linarith only [hsa])
        _ = a - s := one_mul _
    exact hstep1.trans hstep2
  · -- Subcase 2b: `θ₂ + θ₃ < π`.
    set t := π - (θ₂ + θ₃) with ht_def
    have ht0 : 0 ≤ t := by linarith
    have hta : t ≤ a := by linarith
    have hcos23 : cos θ₂ + cos θ₃ ≤ t := by
      have hadd : cos θ₂ + cos θ₃ = 2 * sin (t / 2) * cos ((θ₂ - θ₃) / 2) := by
        rw [cos_add_cos, show (θ₂ + θ₃) / 2 = π / 2 - t / 2 by rw [ht_def]; ring,
          cos_pi_div_two_sub]
      have hsin_nn : 0 ≤ sin (t / 2) :=
        sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_gt_d6])
      have hsin_le : sin (t / 2) ≤ t / 2 := sin_le (by linarith)
      have hcos_le : cos ((θ₂ - θ₃) / 2) ≤ 1 := cos_le_one _
      rw [hadd]
      nlinarith only [hsin_nn, hsin_le, hcos_le]
    have h1cos : 1 - cos a ≤ 0.15 * a := by
      have hdouble : 1 - cos a = 2 * sin (a / 2) ^ 2 := by
        have h := cos_two_mul' (a / 2)
        rw [show 2 * (a / 2) = a by ring] at h
        linarith [sin_sq_add_cos_sq (a / 2)]
      have hsin_nn : 0 ≤ sin (a / 2) :=
        sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_gt_d6])
      have hsin_le : sin (a / 2) ≤ a / 2 := sin_le (by linarith)
      have hsq : sin (a / 2) ^ 2 ≤ (a / 2) ^ 2 := pow_le_pow_left₀ hsin_nn hsin_le 2
      have hsq_eq : 2 * (a / 2) ^ 2 = a * a / 2 := by ring
      have hmul : a * a ≤ 0.292 * a := mul_le_mul_of_nonneg_right ha_le ha0
      linarith only [hdouble, hsq, hsq_eq, hmul, ha0]
    have hnum : 1 + cos θ₁ + cos θ₂ + cos θ₃ ≤ 0.575 * (a + t) := by
      rw [hcos1]
      linarith only [h1cos, hcos23, hta]
    have hrhs : 1 - (θ₁ + θ₂ + θ₃) / (2 * π) = (a + t) / (2 * π) := by
      rw [ha_def, ht_def]
      field_simp [hpi.ne']
      ring
    rw [hrhs]
    have hstep1 : beta * ((1 + cos θ₁ + cos θ₂ + cos θ₃) / 4) ≤
        (4 / 5 : ℝ) * (0.575 * (a + t) / 4) := by
      have h1 : beta * ((1 + cos θ₁ + cos θ₂ + cos θ₃) / 4) ≤
          beta * (0.575 * (a + t) / 4) :=
        mul_le_mul_of_nonneg_left (by linarith only [hnum]) hβ_pos.le
      have h2 : beta * (0.575 * (a + t) / 4) ≤ (4 / 5 : ℝ) * (0.575 * (a + t) / 4) :=
        mul_le_mul_of_nonneg_right hβ_hi (by linarith only [ha0, ht0])
      exact h1.trans h2
    have hstep2 : (4 / 5 : ℝ) * (0.575 * (a + t) / 4) ≤ (a + t) / (2 * π) := by
      rw [le_div_iff₀ (by positivity)]
      have hπ : 2 * π ≤ 6.3 := by linarith [pi_lt_d6]
      have hcoeff : (4 / 5 : ℝ) * (0.575 / 4) * (2 * π) ≤ 1 := by linarith only [hπ]
      calc (4 / 5 : ℝ) * (0.575 * (a + t) / 4) * (2 * π)
          = ((4 / 5 : ℝ) * (0.575 / 4) * (2 * π)) * (a + t) := by ring
        _ ≤ 1 * (a + t) := mul_le_mul_of_nonneg_right hcoeff (by linarith only [ha0, ht0])
        _ = a + t := one_mul _
    exact hstep1.trans hstep2

private theorem beta_mul_arcScore_angles_ordered {θ₁ θ₂ θ₃ : ℝ}
    (h10 : 0 ≤ θ₁) (h1π : θ₁ ≤ π) (h20 : 0 ≤ θ₂) (h2π : θ₂ ≤ π)
    (h30 : 0 ≤ θ₃) (h3π : θ₃ ≤ π)
    (h21 : θ₂ ≤ θ₁) (h31 : θ₃ ≤ θ₁)
    (htri : θ₁ ≤ θ₂ + θ₃) (hsum : θ₁ + θ₂ + θ₃ ≤ 2 * π) :
    beta * ((1 + cos θ₁ + cos θ₂ + cos θ₃) / 4) ≤ 1 - (θ₁ + θ₂ + θ₃) / (2 * π) := by
  rcases le_or_gt θ₁ (2.85 : ℝ) with hle285 | hgt285
  · exact beta_mul_arcScore_angles_small h10 h20 h30 hle285 (h21.trans hle285) (h31.trans hle285)
  · exact beta_mul_arcScore_angles_large h1π h20 h2π h30 h3π hgt285 htri hsum

/-- Goemans–Williamson Lemma 7.3.2 (p. 1139), applied to the reference vector, the tail vector,
and the negative of the head vector. This is a per-arc inequality, not a ratio; it also states
the bound when the arc's relaxation contribution is zero or negative. -/
theorem beta_mul_arcScore_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (r u v : E) (hr : ‖r‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    beta * arcScore (inner ℝ r u) (inner ℝ r v) (inner ℝ u v) ≤
      1 - (Real.arccos (inner ℝ r u) + Real.arccos (-(inner ℝ r v)) +
        Real.arccos (-(inner ℝ u v))) / (2 * Real.pi) := by
  set w : E := -v
  have hw : ‖w‖ = 1 := by simp [w, hv]
  have hnw : ‖-w‖ = 1 := by simp [w, hv]
  set θ₁ := arccos (inner ℝ r u)
  set θ₂ := arccos (inner ℝ r w)
  set θ₃ := arccos (inner ℝ u w)
  have hru : |inner ℝ r u| ≤ 1 := by
    have := abs_real_inner_le_norm r u; rwa [hr, hu, one_mul] at this
  have hrw : |inner ℝ r w| ≤ 1 := by
    have := abs_real_inner_le_norm r w; rwa [hr, hw, one_mul] at this
  have huw : |inner ℝ u w| ≤ 1 := by
    have := abs_real_inner_le_norm u w; rwa [hu, hw, one_mul] at this
  have hc1 : cos θ₁ = inner ℝ r u := cos_arccos (abs_le.1 hru).1 (abs_le.1 hru).2
  have hc2 : cos θ₂ = -(inner ℝ r v) := by
    have h := cos_arccos (abs_le.1 hrw).1 (abs_le.1 hrw).2
    simpa [θ₂, w, inner_neg_right] using h
  have hc3 : cos θ₃ = -(inner ℝ u v) := by
    have h := cos_arccos (abs_le.1 huw).1 (abs_le.1 huw).2
    simpa [θ₃, w, inner_neg_right] using h
  have hθ2 : θ₂ = arccos (-(inner ℝ r v)) := by simp [θ₂, w, inner_neg_right]
  have hθ3 : θ₃ = arccos (-(inner ℝ u v)) := by simp [θ₃, w, inner_neg_right]
  have harc : arcScore (inner ℝ r u) (inner ℝ r v) (inner ℝ u v) =
      (1 + cos θ₁ + cos θ₂ + cos θ₃) / 4 := by
    unfold arcScore
    linarith
  rw [harc, ← hθ2, ← hθ3]
  have htri1 : θ₁ ≤ θ₂ + θ₃ := by
    have h := arccos_inner_le_add r w u hr hw hu
    rwa [real_inner_comm u w] at h
  have htri2 : θ₂ ≤ θ₁ + θ₃ := arccos_inner_le_add r u w hr hu hw
  have htri3 : θ₃ ≤ θ₁ + θ₂ := by
    have h := arccos_inner_le_add u r w hu hr hw
    rwa [real_inner_comm r u] at h
  have hsum : θ₁ + θ₂ + θ₃ ≤ 2 * π := by
    have h := arccos_inner_le_add r (-w) u hr hnw hu
    have h1 : arccos (inner ℝ r (-w)) = π - θ₂ := by
      simp [θ₂, inner_neg_right, arccos_neg]
    have h2 : arccos (inner ℝ (-w) u) = π - θ₃ := by
      simp [θ₃, inner_neg_left, real_inner_comm u w, arccos_neg]
    linarith
  have h10 : 0 ≤ θ₁ := arccos_nonneg _
  have h1π : θ₁ ≤ π := arccos_le_pi _
  have h20 : 0 ≤ θ₂ := arccos_nonneg _
  have h2π : θ₂ ≤ π := arccos_le_pi _
  have h30 : 0 ≤ θ₃ := arccos_nonneg _
  have h3π : θ₃ ≤ π := arccos_le_pi _
  rcases le_total θ₂ θ₁ with h21 | h12 <;> rcases le_total θ₃ θ₁ with h31 | h13
  · exact beta_mul_arcScore_angles_ordered h10 h1π h20 h2π h30 h3π h21 h31 htri1 hsum
  · have h := beta_mul_arcScore_angles_ordered h30 h3π h10 h1π h20 h2π h13 (h21.trans h13) htri3
      (by linarith)
    have heq1 : 1 + cos θ₃ + cos θ₁ + cos θ₂ = 1 + cos θ₁ + cos θ₂ + cos θ₃ := by ring
    have heq2 : θ₃ + θ₁ + θ₂ = θ₁ + θ₂ + θ₃ := by ring
    rwa [heq1, heq2] at h
  · rcases le_total θ₃ θ₂ with h32 | h23
    · have h := beta_mul_arcScore_angles_ordered h20 h2π h10 h1π h30 h3π h12 h32 htri2
        (by linarith)
      have heq1 : 1 + cos θ₂ + cos θ₁ + cos θ₃ = 1 + cos θ₁ + cos θ₂ + cos θ₃ := by ring
      have heq2 : θ₂ + θ₁ + θ₃ = θ₁ + θ₂ + θ₃ := by ring
      rwa [heq1, heq2] at h
    · have h := beta_mul_arcScore_angles_ordered h30 h3π h10 h1π h20 h2π (h12.trans h23) h23 htri3
        (by linarith)
      have heq1 : 1 + cos θ₃ + cos θ₁ + cos θ₂ = 1 + cos θ₁ + cos θ₂ + cos θ₃ := by ring
      have heq2 : θ₃ + θ₁ + θ₂ = θ₁ + θ₂ + θ₃ := by ring
      rwa [heq1, heq2] at h
  · rcases le_total θ₃ θ₂ with h32 | h23
    · have h := beta_mul_arcScore_angles_ordered h20 h2π h10 h1π h30 h3π h12 h32 htri2
        (by linarith)
      have heq1 : 1 + cos θ₂ + cos θ₁ + cos θ₃ = 1 + cos θ₁ + cos θ₂ + cos θ₃ := by ring
      have heq2 : θ₂ + θ₁ + θ₃ = θ₁ + θ₂ + θ₃ := by ring
      rwa [heq1, heq2] at h
    · have h := beta_mul_arcScore_angles_ordered h30 h3π h10 h1π h20 h2π h13 h23 htri3
        (by linarith)
      have heq1 : 1 + cos θ₃ + cos θ₁ + cos θ₂ = 1 + cos θ₁ + cos θ₂ + cos θ₃ := by ring
      have heq2 : θ₃ + θ₁ + θ₂ = θ₁ + θ₂ + θ₃ := by ring
      rwa [heq1, heq2] at h

end MathlibExt.Combinatorics.Optimization.GoemansWilliamson.MaxDiCut
