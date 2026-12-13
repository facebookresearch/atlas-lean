/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Series.CauchyProducts
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Instances.Nat

/-!
# Universal Cauchy-product multipliers for ordered real series

Mertens' theorem gives one direction: an absolutely summable factor can multiply every
convergent series. Conversely, a factor not absolutely summable already fails on a series
summing to zero, with unbounded product partial sums. The finite-horizon amplification is
the sum of the absolute values of the coefficients used up to that horizon.
-/

public section

open Filter Finset Topology AdditiveCombinatorics
open MathlibExt.Analysis.Series.RiemannRearrangementWanted
open scoped ZeroAtInfty

namespace RealSeries

private abbrev ps (a : ℕ → ℝ) (k : ℕ) := ∑ i ∈ range k, a i
private abbrev mass (a : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range (n + 1), |a i|
private abbrev act (a f : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range (n + 1), a i * f (n - i)

private lemma partial_conv (a b : ℕ → ℝ) (n : ℕ) :
    ps (sumConv a b) (n + 1) = act a (fun k ↦ ps b (k + 1)) n := by
  have H := congrFun (sumConv_assoc a b (fun _ ↦ (1 : ℝ))) n
  simpa only [ps, act, sumConv_apply, mul_one] using H

private def diff (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | n + 1 => f (n+1) - f n

private lemma partial_diff (f : ℕ → ℝ) (n : ℕ) : ps (diff f) (n+1) = f n := by
  induction n with
  | zero => simp [ps, diff]
  | succ n ih =>
    change ∑ i ∈ range (n + 1 + 1), diff f i = _
    rw [sum_range_succ]; change ps (diff f) (n + 1) + (f (n + 1) - f n) = _
    rw [ih]; abel

private lemma diff_zero (f : C₀(ℕ, ℝ)) : OrderedHasSum (diff f) 0 := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [partial_diff, cocompact_eq_atTop] using zero_at_infty f

private lemma bound_act (a f : ℕ → ℝ) (n : ℕ) {M : ℝ} (hf : ∀ k, |f k| ≤ M) :
    |act a f n| ≤ mass a n * M := by
  apply (abs_sum_le_sum_abs ..).trans
  rw [sum_mul]; apply sum_le_sum
  intro i _; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf _) (abs_nonneg _)

private noncomputable def row (a : ℕ → ℝ) (n : ℕ) : C₀(ℕ, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ({ toFun := fun f ↦ act a f n
       map_add' := fun f g ↦ by simp [act, mul_add, sum_add_distrib]
       map_smul' := fun c f ↦ by simp [act, mul_left_comm, mul_sum] } : C₀(ℕ, ℝ) →ₗ[ℝ] ℝ)
    (mass a n) (fun f ↦ bound_act a f n (M := ‖f‖) (fun k ↦ f.toBCF.norm_coe_le_norm k))

private noncomputable def probe (a : ℕ → ℝ) (n : ℕ) : C₀(ℕ, ℝ) where
  toFun k := if k ≤ n then (if 0 ≤ a (n-k) then 1 else -1) else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_atTop]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop n] with k hk
    simp [not_le.mpr hk]

private lemma probe_abs (a : ℕ → ℝ) (n k : ℕ) : |probe a n k| ≤ 1 := by
  change |if k ≤ n then (if 0 ≤ a (n-k) then 1 else -1) else (0 : ℝ)| ≤ 1
  split_ifs <;> norm_num

private lemma probe_mass (a : ℕ → ℝ) (n : ℕ) : act a (probe a n) n = mass a n := by
  apply sum_congr rfl; intro i hi
  have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  change a i * (if n-i ≤ n then (if 0 ≤ a (n-(n-i)) then 1 else -1) else 0) = |a i|
  rw [ite_eq_left (Nat.sub_le ..), Nat.sub_sub_self hi']
  split_ifs with h
  · simp [abs_of_nonneg h]
  · simp [abs_of_neg (lt_of_not_ge h)]

/-- **Sharp finite-horizon amplification of a Cauchy product on zero-sum inputs.**
Fix real coefficients $a$ and a horizon $n$. Among real series $b$ whose ordered sum is
zero and whose partial sums have absolute value at most one, the largest possible absolute
partial sum of the Cauchy product through term $n$ is $\sum_{i=0}^n|a_i|$.

Source: proved here. -/
theorem isGreatest_abs_partial_sumConv (a : ℕ → ℝ) (n : ℕ) :
    IsGreatest {v : ℝ | ∃ b : ℕ → ℝ, OrderedHasSum b 0 ∧ (∀ k, |∑ i ∈ range k, b i| ≤ 1) ∧
      v = |∑ j ∈ range (n+1), sumConv a b j|} (∑ i ∈ range (n+1), |a i|) := by
  have hn : 0 ≤ mass a n := sum_nonneg fun _ _ ↦ abs_nonneg _
  constructor
  · refine ⟨diff (probe a n), diff_zero _, ?_, ?_⟩
    · intro k; cases k with
      | zero => simp
      | succ k => simpa only [← partial_diff (probe a n) k] using probe_abs a n k
    · change mass a n = |ps (sumConv a (diff (probe a n))) (n + 1)|
      rw [partial_conv]; simp only [partial_diff, probe_mass, abs_of_nonneg hn]
  · rintro v ⟨b,_,hb,rfl⟩
    change |ps (sumConv a b) (n + 1)| ≤ mass a n
    rw [partial_conv]
    simpa only [mul_one] using bound_act a (fun k ↦ ps b (k+1)) n (fun k ↦ hb (k+1))

/-- **Least uniform amplification bound for an absolutely summable Cauchy factor.**
Let $a$ be an absolutely summable real sequence. Over all horizons and all real series
summing in order to zero with partial sums in $[-1,1]$, the least common bound on the
absolute product partial sums is $\sum_{i\ge0}|a_i|$. No finite horizon need attain it.

Source: proved here. -/
theorem isLeast_uniform_partial_sumConv_bound {a : ℕ → ℝ} (ha : Summable (fun i ↦ |a i|)) :
    IsLeast {C : ℝ | ∀ b : ℕ → ℝ, OrderedHasSum b 0 → (∀ k, |∑ i ∈ range k, b i| ≤ 1) →
      ∀ n, |∑ j ∈ range n, sumConv a b j| ≤ C} (∑' i, |a i|) := by
  constructor
  · intro b hb hB n
    cases n with
    | zero => simpa using tsum_nonneg (fun i ↦ abs_nonneg (a i))
    | succ n =>
      have h := (isGreatest_abs_partial_sumConv a n).2 ⟨b,hb,hB,rfl⟩
      exact h.trans (ha.sum_le_tsum _ (fun i _ ↦ abs_nonneg _))
  · intro C hC
    have h (n : ℕ) : mass a n ≤ C := by
      obtain ⟨b,hb,hB,hv⟩ := (isGreatest_abs_partial_sumConv a n).1
      exact hv.trans_le (hC b hb hB (n+1))
    exact le_of_tendsto ((tendsto_add_atTop_iff_nat 1).mpr ha.hasSum.tendsto_sum_nat)
      (Eventually.of_forall h)

private lemma abs_summable_of_pointwise (a : ℕ → ℝ)
    (h : ∀ b, OrderedHasSum b 0 → ∃ M : ℝ, ∀ k, |ps (sumConv a b) k| ≤ M) :
    Summable (fun i ↦ |a i|) := by
  have hp (f : C₀(ℕ, ℝ)) : ∃ M : ℝ, ∀ n, ‖row a n f‖ ≤ M := by
    obtain ⟨M,hM⟩ := h (diff f) (diff_zero f)
    refine ⟨M, fun n ↦ ?_⟩
    have H := hM (n+1); rw [partial_conv] at H
    change |act a f n| ≤ M
    simpa only [partial_diff] using H
  obtain ⟨C,hC⟩ := banach_steinhaus hp
  have hm (n : ℕ) : mass a n ≤ C := by
    have hnorm : ‖probe a n‖ ≤ 1 := (BoundedContinuousFunction.norm_le (f := (probe a n).toBCF)
      zero_le_one).mpr (probe_abs a n)
    have H := (row a n).le_opNorm (probe a n)
    change |act a (probe a n) n| ≤ _ at H
    rw [probe_mass, abs_of_nonneg (sum_nonneg fun _ _ ↦ abs_nonneg _)] at H
    exact H.trans ((mul_le_of_le_one_right (norm_nonneg _) hnorm).trans (hC n))
  apply summable_of_sum_range_le (c := C) (fun _ ↦ abs_nonneg _)
  intro n; cases n with
  | zero => simpa using (norm_nonneg (row a 0)).trans (hC 0)
  | succ n => exact hm n

/-- **Failure of absolute summability produces an unbounded Cauchy product.**
If $\sum_i|a_i|$ diverges, one can choose a single real series $b$ with ordered sum zero
such that the absolute values of the ordered partial sums of its Cauchy product with $a$
are unbounded.

Source: proved here. -/
theorem exists_zero_sum_unbounded_sumConv {a : ℕ → ℝ} (ha : ¬ Summable (fun i ↦ |a i|)) :
    ∃ b : ℕ → ℝ, OrderedHasSum b 0 ∧ ∀ M : ℝ, ∃ k, M < |∑ i ∈ range k, sumConv a b i| := by
  by_contra! h
  apply ha; apply abs_summable_of_pointwise a
  intro b hb; simpa only [not_lt] using h b hb

/-- **Universal Cauchy-product multipliers are exactly the absolutely summable factors.**
A real series $a$ has absolutely summable terms if and only if its Cauchy product with
every real series having an ordered sum also has an ordered sum. No convergence of $a$
is assumed on the multiplier side.

Source: proved here. -/
theorem summable_abs_iff_universal_sumConv (a : ℕ → ℝ) :
    Summable (fun i ↦ |a i|) ↔ ∀ b : ℕ → ℝ, (∃ B, OrderedHasSum b B) →
      ∃ C, OrderedHasSum (sumConv a b) C := by
  constructor
  · rintro ha b ⟨B,hB⟩
    exact ⟨_, orderedHasSum_sumConv ha.of_abs.hasSum.tendsto_sum_nat hB (Or.inl ha)⟩
  · intro h; apply abs_summable_of_pointwise a
    intro b hb; obtain ⟨C,hC⟩ := h b ⟨0,hb⟩
    obtain ⟨M,hM⟩ := hC.abs.bddAbove_range
    exact ⟨M,fun n ↦ hM (Set.mem_range_self n)⟩

end RealSeries
