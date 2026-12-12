/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.FiniteMaxBarrier
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted ℓ¹ estimates for cooperative linear equations

An upper bound for every weighted column sum of a Metzler matrix controls the weighted sum
of absolute values along its time-dependent linear equation. The proof takes right slopes of
the maximum of the signed linear functionals, including at zero coordinates.
-/

@[expose] public section

namespace MathlibExt.Analysis.ODE

open Filter Set
open scoped BigOperators Topology

private def sgnBit (b : Bool) : ℝ := if b then 1 else -1

private theorem signed_le (b : Bool) (u : ℝ) : sgnBit b * u ≤ |u| := by
  cases b <;> simp [sgnBit, le_abs_self, neg_le_abs]

private theorem sup_signed_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (w x : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    Finset.univ.sup' Finset.univ_nonempty (fun s : ι → Bool => ∑ i, w i * (sgnBit (s i) * x i)) =
      ∑ i, w i * |x i| := by
  classical
  apply le_antisymm
  · exact (Finset.sup'_le_iff _ _).mpr fun s _ => Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (signed_le _ _) (hw i)
  · let s (i : ι) := decide (0 ≤ x i)
    have hsign (i : ι) : sgnBit (s i) * x i = |x i| := by
      by_cases hi : 0 ≤ x i
      · simp [s, sgnBit, hi, abs_of_nonneg hi]
      · simp [s, sgnBit, hi, abs_of_neg (lt_of_not_ge hi)]
    simpa only [hsign] using (Finset.le_sup' (fun b : ι → Bool => ∑ i, w i * (sgnBit (b i) * x i))
      (Finset.mem_univ s))

/-- **Weighted ℓ¹ estimate for a cooperative linear equation.** Let the index set be finite,
let `a ≤ b`, and let all weights `wᵢ` be positive. At every `t ∈ [a,b]`, including both
endpoints, assume each real-time coordinate `zᵢ` has the two-sided derivative `∑ⱼ Aᵢⱼ(t) zⱼ(t)`.
If throughout the interval the off-diagonal coefficients are nonnegative and every weighted
column sum satisfies `∑ᵢ wᵢ Aᵢⱼ(t) ≤ k wⱼ`, then the final weighted ℓ¹ norm is bounded by its
initial value times `exp(k(b−a))`. No regularity of the coefficients beyond these hypotheses
is needed.

Sources: Zarai, Margaliot and Tuller (2017), doi:10.1371/journal.pone.0182178, supplementary
proofs of Propositions 2 and 3 (column sums and diagonal changes of norm); finite-dimensional
weighted differential inequality derived here. -/
theorem weighted_l1_le_exp_of_column_sum {ι : Type*} [Fintype ι]
    {a b k : ℝ} (hab : a ≤ b) {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    {A : ℝ → ι → ι → ℝ} {z : ℝ → ι → ℝ}
    (hz : ∀ t ∈ Icc a b, ∀ i, HasDerivAt (fun s => z s i) (∑ j, A t i j * z t j) t)
    (hpos : ∀ t ∈ Icc a b, ∀ i j, i ≠ j → 0 ≤ A t i j)
    (hcol : ∀ t ∈ Icc a b, ∀ j, (∑ i, w i * A t i j) ≤ k * w j) :
    (∑ i, w i * |z b i|) ≤ Real.exp (k * (b - a)) * ∑ i, w i * |z a i| := by
  classical
  let g (s : ι → Bool) (t : ℝ) := ∑ i, w i * (sgnBit (s i) * z t i)
  let d (s : ι → Bool) (t : ℝ) := ∑ i, w i * (sgnBit (s i) * (∑ j, A t i j * z t j))
  let V (t : ℝ) := ∑ i, w i * |z t i|
  have hsup (t : ℝ) : Finset.univ.sup' Finset.univ_nonempty (fun s => g s t) = V t :=
    sup_signed_eq w (z t) fun i => (hw i).le
  have hd (s) (t) (ht : t ∈ Icc a b) : HasDerivAt (g s) (d s t) t :=
    HasDerivAt.fun_sum fun i _ => ((hz t ht i).const_mul (sgnBit (s i))).const_mul (w i)
  have hactive (t) (ht : t ∈ Icc a b) (s) (hs : g s t = V t) : d s t ≤ k * V t := by
    have heq := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun i _ =>
      mul_le_mul_of_nonneg_left (signed_le (s i) (z t i)) (hw i).le)).mp hs
    have hs' (j) : sgnBit (s j) * z t j = |z t j| :=
      mul_left_cancel₀ (hw j).ne' (heq j (Finset.mem_univ j))
    calc d s t = ∑ j, ∑ i, (w i * A t i j) * (sgnBit (s i) * z t j) := by
            dsimp only [d]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro i _
            simp only [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
      _ ≤ ∑ j, ∑ i, (w i * A t i j) * |z t j| := by
        apply Finset.sum_le_sum
        intro j _
        apply Finset.sum_le_sum
        intro i _
        by_cases hij : i = j
        · subst i; rw [hs']
        · exact mul_le_mul_of_nonneg_left (signed_le _ _) (mul_nonneg (hw i).le (hpos t ht i j hij))
      _ ≤ ∑ j, (k * w j) * |z t j| := by
        apply Finset.sum_le_sum
        intro j _
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hcol t ht j) (abs_nonneg _)
      _ = k * V t := by simp only [V, Finset.mul_sum, mul_assoc]
  have hc : ContinuousOn V (Icc a b) := by
    have hv : V = fun t => Finset.univ.sup' Finset.univ_nonempty (fun s => g s t) :=
      funext fun t => (hsup t).symm
    rw [hv]
    exact ContinuousOn.finset_sup'_apply Finset.univ_nonempty fun s _ t ht =>
      (hd s t ht).continuousAt.continuousWithinAt
  have hder : ∀ t ∈ Ico a b, ∀ r, k * V t < r →
      ∃ᶠ u in 𝓝[>] t, (u - t)⁻¹ * (V u - V t) < r := by
    intro t ht r hr
    have ht' := Ico_subset_Icc_self ht
    have h := eventually_slope_sup'_lt (fun s => hd s t ht') (r := r) (by
      intro s hs
      exact (hactive t ht' s (hs.trans (hsup t))).trans_lt hr)
    simpa only [slope_def_field, hsup, div_eq_inv_mul] using h.frequently
  have h := le_gronwallBound_of_liminf_deriv_right_le (δ := V a) (K := k) (ε := 0)
    hc hder le_rfl (fun _ _ => by simp) b ⟨hab, le_rfl⟩
  simpa only [gronwallBound_ε0, mul_comm (V a)] using h

/-- **Strict weighted column bound on a finite chain.** Fix `m+1` indices, nonnegative losses
`c` with positive loss at zero, a positive column-sum bound `M` and a positive backward transfer
bound `δ`. For every `ε>0` there are weights `1 ≤ wᵢ ≤ 1+ε` and `k<0` such that every nonnegative
transfer array `Q` with sums `∑ᵢ Qᵢⱼ ≤ M` and `Qⱼ,ⱼ₊₁ ≥ δ` satisfies
`∑ᵢ (wᵢ−wⱼ)Qᵢⱼ − wⱼcⱼ ≤ kwⱼ` for every column. Other transfers need not be nearest-neighbor.

Sources: Zarai, Margaliot and Tuller (2017), doi:10.1371/journal.pone.0182178, supplement,
proof of Proposition 3; the geometric choice of weight increments and the extension to arbitrary
additional nonnegative transfers are derived here. -/
theorem exists_chain_weights {m : ℕ} {c : Fin (m + 1) → ℝ} (hc : ∀ j, 0 ≤ c j)
    (hc₀ : 0 < c 0) {M δ ε : ℝ} (hM : 0 < M) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ w : Fin (m + 1) → ℝ, (∀ i, w i ∈ Icc 1 (1 + ε)) ∧ ∃ k < 0,
      ∀ Q : Fin (m + 1) → Fin (m + 1) → ℝ, (∀ i j, 0 ≤ Q i j) →
      (∀ j, ∑ i, Q i j ≤ M) → (∀ j : Fin m, δ ≤ Q j.castSucc j.succ) →
      ∀ j, (∑ i, (w i - w j) * Q i j) - w j * c j ≤ k * w j := by
  classical
  let h := min ε (c 0 / (2 * M))
  have hh : 0 < h := lt_min hε (by positivity)
  have hsmall : h * M < c 0 := by
    have H := (le_div_iff₀ (by positivity : 0 < 2 * M)).mp (min_le_right ε (c 0 / (2 * M)))
    dsimp only [h]; linarith
  let q := δ / (M + δ)
  have hq : 0 < q := div_pos hδ (add_pos hM hδ)
  have hq₁ : q < 1 := (div_lt_one (add_pos hM hδ)).mpr (by linarith)
  have hqM : q * M < δ := by
    have H : q * (M + δ) = δ := div_mul_cancel₀ _ (add_pos hM hδ).ne'
    nlinarith [mul_pos hq hδ]
  let w (j : Fin (m + 1)) := 1 + h * (1 - q ^ j.val)
  have hw (j) : w j ∈ Icc 1 (1 + ε) := by
    have hu : q ^ (j : Fin (m + 1)).val ≤ 1 := pow_le_one₀ hq.le hq₁.le
    have hh' : h ≤ ε := min_le_left _ _
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg hh.le (sub_nonneg.mpr hu))
    · exact add_le_add_right ((mul_le_of_le_one_right hh.le
        (sub_le_self _ (pow_nonneg hq.le _))).trans hh') _
  have hw₀ (j) : 0 < w j := lt_of_lt_of_le zero_lt_one (hw j).1
  let B : Fin (m + 1) → ℝ := Fin.cases (h * M - c 0) (fun j => h * q ^ j.val * (q * M - δ))
  have hB (j) : B j < 0 := by
    refine Fin.cases (sub_neg.mpr hsmall) (fun i => ?_) j
    exact mul_neg_of_pos_of_neg (mul_pos hh (pow_pos hq _)) (sub_neg.mpr hqM)
  let k := Finset.univ.sup' Finset.univ_nonempty (fun j => B j / w j)
  refine ⟨w, hw, k, (Finset.sup'_lt_iff _).mpr
    (fun i _ => div_neg_of_neg_of_pos (hB i) (hw₀ i)), ?_⟩
  intro Q hQ hsum hstep j
  have hratio : B j ≤ k * w j := (div_le_iff₀ (hw₀ j)).mp
    (Finset.le_sup' (fun i => B i / w i) (Finset.mem_univ j))
  apply le_trans _ hratio
  have hid (j) : (∑ i, (w i - w j) * Q i j) =
      h * (q ^ j.val * (∑ i, Q i j) - ∑ i, q ^ i.val * Q i j) := by
    simp only [mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _; dsimp [w]; ring
  rw [hid]
  refine Fin.cases ?_ (fun i => ?_) j
  · change h * (q ^ (0 : Fin (m + 1)).val * _ - _) - w 0 * c 0 ≤ h * M - c 0
    simp only [w, Fin.val_zero, pow_zero, sub_self, mul_zero, add_zero, one_mul]
    have H := Finset.sum_nonneg (s := Finset.univ) (fun i _ =>
      mul_nonneg (pow_nonneg hq.le i.val) (hQ i 0))
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left ((sub_le_self _ H).trans (hsum 0)) hh.le) _
  · change h * (q ^ (i.val + 1) * _ - _) - w i.succ * c i.succ ≤ h * q ^ i.val * (q * M - δ)
    have Hl := (mul_le_mul_of_nonneg_left (hstep i) (pow_nonneg hq.le i.val)).trans
      (Finset.single_le_sum (f := fun l => q ^ l.val * Q l i.succ)
        (fun l _ => mul_nonneg (pow_nonneg hq.le _) (hQ _ _)) (Finset.mem_univ i.castSucc))
    calc _ ≤ h * (q ^ (i.val + 1) * M - q ^ i.val * δ) := by
            apply (sub_le_self _ (mul_nonneg (hw₀ _).le (hc _))).trans
            exact mul_le_mul_of_nonneg_left (sub_le_sub
              (mul_le_mul_of_nonneg_left (hsum _) (pow_nonneg hq.le _)) Hl) hh.le
      _ = _ := by rw [pow_succ]; ring

end MathlibExt.Analysis.ODE
