/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Recovering an initial increment from noisy samples

The secant from zero to `n + 1` averages the first `n + 1` increments. Each increment
can differ from the initial one by the sum of all preceding curvature budgets.
If sample error bounds do not decrease, the infimum of the resulting secant bounds
is sharp even for arbitrary estimators of the entire stream. Requiring only that
each answer be fixed by some finite prefix changes the infimum test to an existence test.
-/

@[expose] public section

namespace MathlibExt.Analysis.Numerical

open Finset

/-- Error bound for the secant through samples `0` and `n + 1`, with observation errors
bounded by `b` and absolute second differences bounded by `K`. -/
noncomputable def secantRadius (b K : ℕ → ℝ) (n : ℕ) : ℝ :=
  (b 0 + b (n + 1) + ∑ i ∈ range (n + 1), ∑ j ∈ range i, K j) / ((n : ℝ) + 1)

/-- `F` recovers the first increment to error `R` from every observation stream `y`
within the pointwise error bounds `b` of any signal `x` obeying the curvature bounds `K`. -/
def RecoversIncrement (b K : ℕ → ℝ) (R : ℝ) (F : (ℕ → ℝ) → ℝ) : Prop :=
  ∀ x y : ℕ → ℝ, (∀ i, |x (i + 2) - 2 * x (i + 1) + x i| ≤ K i) →
    (∀ i, |x i - y i| ≤ b i) → |F y - (x 1 - x 0)| ≤ R

variable {b K : ℕ → ℝ} {R : ℝ}

private theorem secant_bound (b K : ℕ → ℝ) (n : ℕ) :
    RecoversIncrement b K (secantRadius b K n) (fun y => (y (n + 1) - y 0) / ((n : ℝ) + 1)) := by
  intro x y hx hy
  let v := x 1 - x 0
  have drift (i : ℕ) : |(x (i + 1) - x i) - v| ≤ ∑ j ∈ range i, K j := by
    induction i with
    | zero => simp [v]
    | succ i ih =>
      rw [sum_range_succ]
      have hi := abs_le.mp ih
      have hk := abs_le.mp (hx i)
      apply abs_le.mpr
      constructor <;> linarith only [hi.1, hi.2, hk.1, hk.2]
  have hs := (abs_sum_le_sum_abs (fun i => (x (i + 1) - x i) - v) (range (n + 1))).trans
    (sum_le_sum fun i _ => drift i)
  rw [sum_sub_distrib, sum_range_sub, sum_const, card_range, nsmul_eq_mul, Nat.cast_succ] at hs
  have hn : 0 < (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h₀ := abs_le.mp (hy 0)
  have h₁ := abs_le.mp (hy (n + 1))
  have h := abs_le.mp hs
  change |(y (n + 1) - y 0) / ((n : ℝ) + 1) - v| ≤ _
  unfold secantRadius
  apply abs_sub_le_iff.mpr
  constructor <;> apply le_of_mul_le_mul_right _ hn <;>
    rw [sub_mul, div_mul_cancel₀ _ hn.ne', div_mul_cancel₀ _ hn.ne'] <;>
    linarith only [h.1, h.2, h₀.1, h₀.2, h₁.1, h₁.2]

-- For every prefix on which no secant rules out v, the same signal is hidden
-- by the all-zero observations. Clipping stops it from leaving the error band below.
private theorem hidden_signal (hb : 0 ≤ b 0) (hm : Monotone b) (hk : ∀ i, 0 ≤ K i)
    (v : ℝ) (hv : 0 ≤ v) :
    ∃ x : ℕ → ℝ, x 1 - x 0 = v ∧ (∀ i, |x (i + 2) - 2 * x (i + 1) + x i| ≤ K i) ∧
      ∀ n, (∀ i < n, v ≤ secantRadius b K i) → |x n| ≤ b n := by
  let C (i : ℕ) := ∑ j ∈ range i, K j
  have step (i : ℕ) : C (i + 1) = C i + K i := sum_range_succ _ _
  have mono : Monotone C := monotone_nat_of_le_succ fun i => by rw [step]; linarith [hk i]
  let d (i : ℕ) := max 0 (v - C i)
  let x (n : ℕ) := -b 0 + ∑ i ∈ range n, d i
  have dx (i : ℕ) : x (i + 1) = x i + d i := by simp [x, sum_range_succ, add_assoc]
  refine ⟨x, by simp [x, d, C, max_eq_right hv], ?_, ?_⟩
  · intro i
    rw [dx (i + 1), dx i]
    have hu : d (i + 1) ≤ d i := max_le_max le_rfl (sub_le_sub_left (mono i.le_succ) _)
    have hl : d i ≤ d (i + 1) + K i := by
      apply max_le
      · exact add_nonneg (le_max_left _ _) (hk i)
      · have ha : v - C (i + 1) ≤ d (i + 1) := le_max_right _ _
        linarith only [ha, step i]
    apply abs_le.mpr
    constructor <;> linarith only [hu, hl, hk i]
  · intro n
    induction n with
    | zero => intro _; simp [x, abs_of_nonneg hb]
    | succ n ih =>
      intro h
      have prev := abs_le.mp (ih fun i hi => h i (by omega))
      have grow := hm n.le_succ
      apply abs_le.mpr
      constructor
      · rw [dx]
        have hn : 0 ≤ d n := le_max_left _ _
        linarith only [prev.1, grow, hn]
      · rcases le_total v (C n) with hn | hn
        · rw [dx, show d n = 0 from max_eq_left (sub_nonpos.mpr hn), add_zero]
          exact prev.2.trans grow
        · have he : ∑ i ∈ range (n + 1), d i = ∑ i ∈ range (n + 1), (v - C i) := by
            refine sum_congr rfl fun i hi => max_eq_right (sub_nonneg.mpr ?_)
            exact (mono (Nat.le_of_lt_succ (mem_range.mp hi))).trans hn
          have hp : 0 < (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have ht := (le_div_iff₀ hp).mp (h n n.lt_succ_self)
          unfold x
          rw [he, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_succ]
          unfold C
          linarith only [ht]

private theorem opposite_bound {F : (ℕ → ℝ) → ℝ} (hF : RecoversIncrement b K R F)
    (x y : ℕ → ℝ) (hx : ∀ i, |x (i + 2) - 2 * x (i + 1) + x i| ≤ K i)
    (hy : ∀ i, |x i - y i| ≤ b i) (he : F y = F (fun i => -y i)) : x 1 - x 0 ≤ R := by
  have hneg := hF (fun i => -x i) (fun i => -y i) (by
    intro i
    have h := abs_le.mp (hx i)
    apply abs_le.mpr
    constructor <;> linarith only [h.1, h.2]) (by
    intro i
    rw [neg_sub_neg, abs_sub_comm]
    exact hy i)
  linarith only [(abs_le.mp (hF x y hx hy)).1, (abs_le.mp hneg).2, he]

/-- For nondecreasing noise bounds, the smallest uniform error achievable using all
observations is the infimum of the secant radii. This infimum need not be attained by
any one secant. No assumption is made on the estimator. -/
theorem exists_initial_difference_estimator_iff (hb : 0 ≤ b 0) (hm : Monotone b)
    (hk : ∀ i, 0 ≤ K i) (R : ℝ) :
    (∃ F, RecoversIncrement b K R F) ↔ sInf (Set.range (secantRadius b K)) ≤ R := by
  let r := sInf (Set.range (secantRadius b K))
  have hn : 0 ∈ lowerBounds (Set.range (secantRadius b K)) := by
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (add_nonneg (add_nonneg hb (hb.trans (hm (Nat.zero_le _))))
      (sum_nonneg fun _ _ => sum_nonneg fun i _ => hk i))
      (add_nonneg (Nat.cast_nonneg _) zero_le_one)
  have hr : 0 ≤ r := le_csInf (Set.range_nonempty _) hn
  constructor
  · rintro ⟨F, hF⟩
    obtain ⟨x, e, hx, hide⟩ := hidden_signal hb hm hk r hr
    have hz (i : ℕ) : |x i - 0| ≤ b i := by
      rw [sub_zero]
      exact hide i fun j _ => csInf_le ⟨0, hn⟩ ⟨j, rfl⟩
    exact e.ge.trans (opposite_bound hF x (fun _ => 0) hx hz (by simp))
  · intro hR
    let S (y : ℕ → ℝ) := {s : ℝ | ∃ x : ℕ → ℝ, s = x 1 - x 0 ∧
      (∀ i, |x (i + 2) - 2 * x (i + 1) + x i| ≤ K i) ∧ ∀ i, |x i - y i| ≤ b i}
    refine ⟨fun y => sSup (S y) - r, ?_⟩
    intro x y hx hy
    have mem : x 1 - x 0 ∈ S y := ⟨x, rfl, hx, hy⟩
    have top : x 1 - x 0 + 2 * r ∈ upperBounds (S y) := by
      rintro _ ⟨z, rfl, hz, hw⟩
      have h : (z 1 - z 0 - (x 1 - x 0)) / 2 ≤ r := by
        apply le_csInf (Set.range_nonempty _)
        rintro _ ⟨n, rfl⟩
        linarith only [(abs_le.mp (secant_bound b K n x y hx hy)).2,
          (abs_le.mp (secant_bound b K n z y hz hw)).1]
      linarith only [h]
    have lo : x 1 - x 0 ≤ sSup (S y) := le_csSup ⟨_, top⟩ mem
    have hi : sSup (S y) ≤ x 1 - x 0 + 2 * r := csSup_le ⟨_, mem⟩ top
    change r ≤ R at hR
    apply abs_le.mpr
    constructor <;> linarith only [lo, hi, hR]

/-- Even when the prefix length can depend on the input, an estimator determined at
every input by some finite prefix meets the error target if and only if a single fixed
secant meets it. Necessity only uses finite determination at the zero stream. -/
theorem exists_finite_estimator_iff_secant (hb : 0 ≤ b 0) (hm : Monotone b)
    (hk : ∀ i, 0 ≤ K i) (R : ℝ) (hR : 0 ≤ R) :
    (∃ F, RecoversIncrement b K R F ∧ ∀ y, ∃ N : ℕ, ∀ z : ℕ → ℝ,
      (∀ i ≤ N, z i = y i) → F z = F y) ↔ ∃ n, secantRadius b K n ≤ R := by
  constructor
  · rintro ⟨F, hF, fin⟩
    obtain ⟨N, fixed⟩ := fin (fun _ => 0)
    by_contra! bad
    have gap (m : ℕ) : ∃ v : ℝ, R < v ∧ ∀ i < m, v ≤ secantRadius b K i := by
      induction m with
      | zero => exact ⟨R + 1, by linarith, fun i hi => by omega⟩
      | succ m ih =>
        obtain ⟨v, hv, h⟩ := ih
        refine ⟨min v (secantRadius b K m), lt_min hv (bad m), ?_⟩
        intro i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
        · exact (min_le_left _ _).trans (h i hlt)
        · exact min_le_right _ _
    obtain ⟨v, hv, hs⟩ := gap N
    obtain ⟨x, e, hx, hide⟩ := hidden_signal hb hm hk v (hR.trans hv.le)
    let y (i : ℕ) := if i ≤ N then 0 else x i
    have hz (i : ℕ) (hi : i ≤ N) : y i = 0 := ite_eq_left hi
    have hy (i : ℕ) : |x i - y i| ≤ b i := by
      by_cases hi : i ≤ N
      · rw [hz i hi, sub_zero]
        exact hide i fun j hj => hs j (hj.trans_le hi)
      · rw [show y i = x i from ite_eq_right hi, sub_self, abs_zero]
        exact hb.trans (hm (Nat.zero_le _))
    have he := (fixed y hz).trans (fixed (fun i => -y i) (fun i hi => by simp [hz i hi])).symm
    exact hv.not_ge (e ▸ opposite_bound hF x y hx hy he)
  · rintro ⟨n, hn⟩
    refine ⟨fun y => (y (n + 1) - y 0) / ((n : ℝ) + 1),
      fun x y hx hy => (secant_bound b K n x y hx hy).trans hn, ?_⟩
    intro y
    exact ⟨n + 1, fun z h => by simp only [h (n + 1) le_rfl, h 0 (Nat.zero_le _)]⟩

end MathlibExt.Analysis.Numerical
