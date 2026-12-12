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
let all weights `wᵢ` be positive, and on `[a,b]` let `zᵢ` have derivative `∑ⱼ Aᵢⱼ(t) zⱼ(t)`.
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

end MathlibExt.Analysis.ODE
