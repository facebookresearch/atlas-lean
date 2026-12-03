/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# A plane splitting tree on a finite time interval

Each binary address has two independent unit exponential hazard budgets. At a birth the old
branch continues on the left with its original birth time, while a new branch starts on the
right at age zero. Running the competing clocks again on the continuing branch uses the
memorylessness of an exponential budget. Only paths reaching the observation time are kept.
See A. Lambert, arXiv:1710.02220v1, pp. 2–4 (properties (⋆) and Figure 1).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace MathlibExt.Probability.ReducedSplitting

/-- Ordered consecutive-tip depths: `none` denotes extinction; `some []` a single tip. -/
abbrev DepthTree := Option (List ℝ)

/-- Graft the mother's (left) and daughter's (right) reduced trees at depth `h`.
Suppress a split with fewer than two surviving branches. -/
def graft (h : ℝ) : DepthTree → DepthTree → DepthTree
  | none, r => r
  | l, none => l
  | some l, some r => some (l ++ h :: r)

/-- First time in `[s,T]` at which the integrated rate from `s` reaches budget `e`, or
`T+1` if it never does. For nonnegative integrable rates the cumulative hazard is continuous. -/
noncomputable def clock (r : ℝ → ℝ) (s T e : ℝ) : ℝ := by
  classical
  let hits := {u ∈ Icc s T | e ≤ ∫ z in s..u, r z}
  exact if hits.Nonempty then sInf hits else T + 1

/-- The independent birth/death budgets at binary heap addresses (root `0`). -/
abbrev Clocks := (ℕ × Bool) → ℝ

/-- Product law of the clocks. The two children of address `v` have disjoint sets of clocks. -/
noncomputable def clockLaw : Measure Clocks :=
  Measure.infinitePi (fun _ : ℕ × Bool => expMeasure 1)

instance : IsProbabilityMeasure clockLaw := by
  have := isProbabilityMeasure_expMeasure (r := 1) (by norm_num)
  unfold clockLaw
  infer_instance

/-- Explore at most `d` successive events on each branch. `b` is the actual birth time and
`s` the current time. A tie strictly before `T` (a null event for these clocks) goes to death.
A tie of two clocks that never ring by `T` gives a surviving tip. An event exactly at `T`
is not used. At zero fuel an unexplored branch is discarded. -/
noncomputable def explore (birth : ℝ → ℝ) (μ : ℝ → ℝ → ℝ) (T : ℝ) (u : Clocks) :
    ℕ → ℕ → ℝ → ℝ → DepthTree
  | 0, _, _, _ => none
  | d + 1, v, b, s =>
      let t := clock birth s T (u (v, false))
      let z := clock (fun y => μ y (y - b)) s T (u (v, true))
      if T ≤ min t z then some []
      else if t < z then graft (T - t)
        (explore birth μ T u d (2 * v + 1) b t)
        (explore birth μ T u d (2 * v + 2) t t)
      else none

/-- The eventual finite-depth encoding starting with one root at zero. A path without a
stabilized value is sent to `none`; finiteness is not assumed in this definition. -/
noncomputable def reducedTree (birth : ℝ → ℝ) (μ : ℝ → ℝ → ℝ) (T : ℝ) (u : Clocks) : DepthTree := by
  classical
  exact if h : ∃ g, ∃ D, ∀ d ≥ D, explore birth μ T u d 0 0 0 = g then h.choose else none

/-- A stabilized exploration determines the reduced tree, independently of the chosen cutoff. -/
theorem reducedTree_eq {birth : ℝ → ℝ} {μ : ℝ → ℝ → ℝ} {T : ℝ} {u : Clocks} {g : DepthTree}
    (D : ℕ) (h : ∀ d ≥ D, explore birth μ T u d 0 0 0 = g) : reducedTree birth μ T u = g := by
  classical
  have he : ∃ g, ∃ D, ∀ d ≥ D, explore birth μ T u d 0 0 0 = g := ⟨g, D, h⟩
  obtain ⟨D', h'⟩ := he.choose_spec
  simpa [reducedTree, he] using
    (h' (max D D') (le_max_right ..)).symm.trans (h (max D D') (le_max_left ..))

/-- With zero rate and a positive budget the clock does not ring by the horizon. -/
theorem clock_zero {s T e : ℝ} (he : 0 < e) : clock (fun _ => 0) s T e = T + 1 := by
  simp [clock, not_le.mpr he]

/-- A unit-rate clock reaches its positive budget at `s + e` if this is within the horizon. -/
theorem clock_one {s T e : ℝ} (he : 0 ≤ e) (hT : s + e ≤ T) :
    clock (fun _ => 1) s T e = s + e := by
  have h : {u ∈ Icc s T | e ≤ ∫ _ in s..u, (1 : ℝ)} = Icc (s + e) T := by
    ext u
    simp only [mem_ofPred_eq, mem_Icc, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    constructor
    · rintro ⟨⟨_, hu⟩, h⟩
      exact ⟨by linarith, hu⟩
    · rintro ⟨h, hu⟩
      exact ⟨⟨by linarith, hu⟩, by linarith⟩
  unfold clock
  dsimp only
  rw [h, ite_eq_left (nonempty_Icc.mpr hT), csInf_Icc hT]

/-- For unit rate a budget beyond the remaining time does not ring by `T`. -/
theorem clock_one_miss {s T e : ℝ} (h : T < s + e) : clock (fun _ => 1) s T e = T + 1 := by
  have hm : ¬ {u ∈ Icc s T | e ≤ ∫ _ in s..u, (1 : ℝ)}.Nonempty := by
    rintro ⟨u, ⟨_, hu⟩, he⟩
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at he
    linarith
  unfold clock
  dsimp only
  rw [ite_eq_right hm]

/-- With neither births nor deaths, positive root budgets give exactly one surviving tip,
not extinction. No assumption on any descendant's budgets is necessary. -/
theorem reducedTree_zero_rates (T : ℝ) (u : Clocks) (hb : 0 < u (0, false))
    (hd : 0 < u (0, true)) : reducedTree (fun _ => 0) (fun _ _ => 0) T u = some [] := by
  apply reducedTree_eq 1
  intro d hd'
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  simp [explore, clock_zero hb, clock_zero hd]

private theorem clockBudget_ae_pos (p : ℕ × Bool) : ∀ᵐ u ∂clockLaw, 0 < u p := by
  have := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  have h : (expMeasure 1).real (Iic 0) = 0 := by
    rw [← cdf_eq_real, cdf_expMeasure_eq zero_lt_one]
    norm_num
  rw [ae_iff]
  change clockLaw (Function.eval p ⁻¹' {z : ℝ | ¬ 0 < z}) = 0
  simp only [not_lt]
  exact ((measurePreserving_eval_infinitePi (fun _ : ℕ × Bool => expMeasure 1) p).measure_preimage
    measurableSet_Iic.nullMeasurableSet).trans ((measureReal_eq_zero_iff).mp h)

/-- Start with one root, no births, and unit mortality. On the independent clock space the
probability of survival to `T > 0` is `exp (-T)`. A clock ringing exactly at the horizon is
counted as survival by `explore`; the exponential marginal gives that point no mass. -/
theorem survival_zero_birth_unit_death {T : ℝ} (hT : 0 < T) :
    clockLaw.real {u | reducedTree (fun _ => 0) (fun _ _ => 1) T u ≠ none} = Real.exp (-T) := by
  have := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  have hproj : MeasurePreserving (Function.eval (0, true)) clockLaw (expMeasure 1) :=
    measurePreserving_eval_infinitePi (fun _ : ℕ × Bool => expMeasure 1) (0, true)
  have hn : NullSingletonClass (expMeasure 1) := by
    unfold expMeasure gammaMeasure
    infer_instance
  have hne : ∀ᵐ u ∂clockLaw, u (0, true) ≠ T := by
    rw [ae_iff]
    simp only [not_not]
    change clockLaw (Function.eval (0, true) ⁻¹' {T}) = 0
    exact (hproj.measure_preimage (measurableSet_singleton T).nullMeasurableSet).trans
      (measure_singleton T)
  have he : {u | reducedTree (fun _ => 0) (fun _ _ => 1) T u ≠ none} =ᵐ[clockLaw]
      Function.eval (0, true) ⁻¹' Ioi T := by
    filter_upwards [clockBudget_ae_pos (0, false), clockBudget_ae_pos (0, true), hne]
      with u hb hd hnot
    rcases lt_or_gt_of_ne hnot with h | h
    · have hg : reducedTree (fun _ => 0) (fun _ _ => 1) T u = none := by
        apply reducedTree_eq 1
        intro d hD
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
        simp [explore, clock_zero hb, clock_one (s := 0) (T := T) hd.le (by simpa using h.le),
          not_le.mpr h, show ¬ T + 1 < u (0, true) by linarith]
      simp [hg, Function.eval, not_lt.mpr h.le]
    · have hg : reducedTree (fun _ => 0) (fun _ _ => 1) T u = some [] := by
        apply reducedTree_eq 1
        intro d hD
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
        simp [explore, clock_zero hb, clock_one_miss (s := 0) (T := T) (e := u (0, true))
          (by simpa using h)]
      simp [hg, Function.eval, h]
  rw [measureReal_congr he, hproj.measureReal_preimage measurableSet_Ioi.nullMeasurableSet,
    ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
    cdf_expMeasure_eq zero_lt_one]
  simp [hT.le]

/-- The cylinder on the tree side: exactly `k` adjacent depths falling into their respective
sets in the order mother-left, daughter-right. Extinction belongs to no such cylinder. -/
def treeRectangle (k : ℕ) (B : ℕ → Set ℝ) : Set DepthTree :=
  {g | ∃ x : Fin k → ℝ, g = some (List.ofFn x) ∧ ∀ i, x i ∈ B i.val}

/-- The tree-side cylinder over all depths is exactly the `k + 1`-tip event. -/
theorem mem_treeRectangle_univ (g : DepthTree) (k : ℕ) :
    g ∈ treeRectangle k (fun _ => univ) ↔ ∃ xs, g = some xs ∧ xs.length = k := by
  constructor
  · rintro ⟨x, rfl, _⟩
    exact ⟨List.ofFn x, rfl, List.length_ofFn⟩
  · rintro ⟨xs, rfl, rfl⟩
    exact ⟨xs.get, by simp, fun _ => trivial⟩

end MathlibExt.Probability.ReducedSplitting
