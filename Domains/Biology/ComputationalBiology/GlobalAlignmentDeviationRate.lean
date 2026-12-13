/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.AlignmentScorePhaseTransitionTendstoGlobalScoreDiv
import Mathlib.Analysis.Subadditive

/-!
# The upper-tail deviation rate of global alignment scores

Concatenating independent blocks makes the upper-tail probabilities supermultiplicative.
Bounded differences separate the limiting negative log probability per letter from zero
above the mean growth rate. Neither argument assumes the threshold itself is positive.

Source: Arratia and Waterman (1994), equation (7) and Theorem 2 (not read; unverified).
Proof derived here.
-/

namespace WantedExt.Biology.ComputationalBiology.AlignmentScorePhaseTransitionWanted

open MeasureTheory ProbabilityTheory Filter Topology
open WantedExt.Biology.ComputationalBiology.SequenceComparisonShared (IIDLetters)
variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

@[expose] public section

/-- **Rate function.** `r(q) = inf_{k ≥ 1} -(1/k) log P(S_k ≥ q k)` (equation (7)), used for
`q ≤ 1`, of either sign, with `P(S_k ≥ q k)` read as `P.real` of the set of outcomes where
`S_k ≥ q k`. For i.i.d. letters from a countable alphabet with measurable singletons, under a
probability measure, these sets are events, and every probability in it is at least
`P(A₁ = B₁) ^ k > 0`: when all `k` letter pairs `(A_i, B_i)` agree, `S_k = k ≥ q k`. For `q > 1`
and `μ, δ ≥ 0` they vanish (`S_k ≤ k`), and `Real.log 0 = 0` makes `rate` `0` there instead of the
source's `∞`. -/
noncomputable def rate (P : Measure Ω) (μ δ : ℝ) (Z : ℕ ⊕ ℕ → Ω → α) (q : ℝ) : ℝ :=
  ⨅ k : ℕ, -Real.log (P.real {ω | q * (k + 1) ≤ globalScore μ δ Z (k + 1) ω}) / (k + 1)

end

namespace GlobalDeviation

open Set Finset

private noncomputable abbrev prob (P : Measure Ω) (μ δ : ℝ) (Z : ℕ ⊕ ℕ → Ω → α) (q : ℝ) (n : ℕ) :=
  P.real {ω | q * n ≤ globalScore μ δ Z n ω}

-- For length one there are only two alignments. The diagonal scores one on equal letters.
private lemma singleton_le {β : Type*} (μ δ : ℝ) (b : β) : 1 ≤ optScore μ δ [b] [b] := by
  classical
  let pair : ℕ × ℕ := (0, 0)
  have fit : IsAlignment [b].length [b].length {pair} := by simp [IsAlignment, pair]
  have finite : {A | IsAlignment [b].length [b].length A}.Finite := by
    apply (Finset.finite_toSet ({pair} : Finset (ℕ × ℕ)).powerset).subset
    intro A h; apply Finset.mem_powerset.mpr
    intro x hx; obtain ⟨i, j⟩ := x
    obtain ⟨hi, hj⟩ := h.1 (i, j) hx
    simp only [List.length_cons, List.length_nil, Nat.zero_add] at hi hj
    have : i = 0 := by omega
    have : j = 0 := by omega
    simp [pair, *]
  have le := le_csSup (finite.image (alignScore μ δ [b] [b])).bddAbove (Set.mem_image_of_mem _ fit)
  simpa [alignScore, pair, optScore, Finset.filter_singleton] using le

private lemma tail_one_pos [Countable α] [MeasurableSingletonClass α] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : ℕ ⊕ ℕ → Ω → α) (hZ : IIDLetters P Z) (μ δ q : ℝ) (hq : q ≤ 1) :
    0 < prob P μ δ Z q 1 := by
  let X := Z (Sum.inl 1); let Y := Z (Sum.inr 1)
  have union : (⋃ b : α, X ⁻¹' {b}) = Set.univ := by ext ω; simp
  have non : P (⋃ b : α, X ⁻¹' {b}) ≠ 0 := by rw [union, measure_univ]; exact one_ne_zero
  obtain ⟨b, pos⟩ := exists_measure_pos_of_not_measure_iUnion_null non
  have same : P (Y ⁻¹' {b}) = P (X ⁻¹' {b}) :=
    (hZ.identDistrib (.inr 0)).measure_mem_eq (measurableSet_singleton b)
  have ind : IndepFun X Y P := hZ.indep.indepFun (i := Sum.inl 0) (j := Sum.inr 0) (by decide)
  have both := ind.measure_inter_preimage_eq_mul {b} {b}
    (measurableSet_singleton b) (measurableSet_singleton b)
  rw [same] at both
  have sub : X ⁻¹' {b} ∩ Y ⁻¹' {b} ⊆ {ω | q * (1 : ℕ) ≤ globalScore μ δ Z 1 ω} := by
    intro ω ⟨hx, hy⟩
    change Z (.inl 1) ω = b at hx; change Z (.inr 1) ω = b at hy
    change q * ((1 : ℕ) : ℝ) ≤ globalScore μ δ Z 1 ω
    simpa only [globalScore, Nat.cast_one, mul_one, window, List.range_one, List.map_cons,
      List.map_nil, Nat.zero_add, Nat.add_zero, hx, hy] using hq.trans (singleton_le μ δ b)
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  exact ((ENNReal.mul_pos pos.ne' pos.ne').trans_le (both ▸ measure_mono sub)).ne'

private lemma limit_of_product {p : ℕ → ℝ} (hp : ∀ n, p n ∈ Icc (0 : ℝ) 1)
    (one : 0 < p 1) (prod : ∀ m n, p m * p n ≤ p (m + n)) :
    (∀ k, 0 < p (k + 1)) ∧
    Tendsto (fun k : ℕ => -Real.log (p (k + 1)) / (k + 1)) atTop
      (𝓝 (⨅ k : ℕ, -Real.log (p (k + 1)) / (k + 1))) := by
  have pos (k : ℕ) : 0 < p (k + 1) := by
    induction k with
    | zero => exact one
    | succ k ih => exact (mul_pos ih one).trans_le (prod (k + 1) 1)
  let u (k : ℕ) := -Real.log (p k)
  have nn (k) : 0 ≤ u k := neg_nonneg.mpr (Real.log_nonpos (hp k).1 (hp k).2)
  have add : Subadditive u := by
    intro m n
    cases m with
    | zero => simpa only [zero_add] using le_add_of_nonneg_left (nn 0) (a := u n)
    | succ m =>
      cases n with
      | zero => simpa only [add_zero] using le_add_of_nonneg_right (nn 0) (a := u (m + 1))
      | succ n =>
        have h := Real.log_le_log (mul_pos (pos m) (pos n)) (prod (m + 1) (n + 1))
        rw [Real.log_mul (pos m).ne' (pos n).ne'] at h
        dsimp only [u]; linarith
  have below : BddBelow (range fun k : ℕ => u k / k) := ⟨0, by
    rintro _ ⟨k, rfl⟩; exact div_nonneg (nn k) (Nat.cast_nonneg _)⟩
  have eq : ((fun n : ℕ => u n / n) '' Ici 1) = range (fun k : ℕ => u (k + 1) / (k + 1)) := by
    ext x; constructor
    · rintro ⟨n, hn, rfl⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by change 1 ≤ n at hn; omega : n ≠ 0)
      exact ⟨k, by simp⟩
    · rintro ⟨k, rfl⟩; exact ⟨k + 1, by simp, by simp⟩
  have lim := (add.tendsto_lim below).comp (tendsto_add_atTop_nat 1)
  rw [Subadditive.lim, eq] at lim
  exact ⟨pos, by simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, u, iInf] using lim⟩

end GlobalDeviation

/-- **Large-deviation rate.** Let two words have jointly i.i.d. letters on a countable alphabet
with measurable singletons. Write $S_n$ for the optimal score of an alignment of the two full
length-$n$ words, with score $1$ for each equal match, $-μ$ for each unequal match and $-δ$ for
each unmatched letter, where $μ,δ\ge0$ are finite. Write $a$ for the supremum over positive $n$
of $\mathbb E[S_n]/n$. For every $a<q\le1$, including negative $q$, the quantities
$-\log P(S_n\ge qn)/n$ converge as $n\to\infty$ to their infimum over positive $n$, and this
infimum is strictly positive.

Source: Arratia and Waterman (1994), Theorem 2 (p.210) and equation (7) (p.205)
(not read; unverified). Proof derived here. -/
public theorem rate_pos [Countable α] [MeasurableSingletonClass α] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : ℕ ⊕ ℕ → Ω → α) (hZ : IIDLetters P Z) (μ δ : ℝ)
    (hμ : 0 ≤ μ) (hδ : 0 ≤ δ) (q : ℝ) (hq₁ : q ≤ 1)
    (hq : growthConst P μ δ Z < q) :
    Tendsto (fun k : ℕ => -Real.log (P.real {ω | q * (k + 1) ≤ globalScore μ δ Z (k + 1) ω}) /
        (k + 1)) atTop (𝓝 (rate P μ δ Z q)) ∧ 0 < rate P μ δ Z q := by
  let p := GlobalDeviation.prob P μ δ Z q
  have facts := GlobalDeviation.limit_of_product (p := p)
    (fun _ => ⟨measureReal_nonneg, measureReal_le_one⟩)
    (GlobalDeviation.tail_one_pos P Z hZ μ δ q hq₁) (globalScore_tail_mul_le P Z hZ μ δ hμ hδ q)
  have lim : Tendsto (fun k : ℕ => -Real.log (p (k + 1)) / (k + 1)) atTop (𝓝 (rate P μ δ Z q)) := by
    simpa only [rate, p, GlobalDeviation.prob, Nat.cast_succ] using facts.2
  refine ⟨by simpa only [p, GlobalDeviation.prob, Nat.cast_succ] using lim, ?_⟩
  let a := growthConst P μ δ Z
  let ε := (q - a) / 2
  have he : 0 < ε := half_pos (sub_pos.mpr hq)
  let c := ε ^ 2 / (1 + μ) ^ 2
  have hc : 0 < c := div_pos (sq_pos_of_pos he) (sq_pos_of_pos (by linarith))
  let E (k : ℕ) := ∫ ω, globalScore μ δ Z k ω ∂P
  have converge := (tendsto_globalScore_div P Z hZ μ δ hμ hδ).1.comp (tendsto_add_atTop_nat 1)
  have avg := converge.eventually_lt_const (show a < a + ε by linarith)
  have bound : ∀ᶠ k : ℕ in atTop, c - Real.log 2 / (k + 1) ≤ -Real.log (p (k + 1)) / (k + 1) := by
    filter_upwards [avg] with k hmean
    have kn : (0 : ℝ) < k + 1 := by positivity
    change E (k + 1) / ((k + 1 : ℕ) : ℝ) < a + ε at hmean
    push_cast at hmean
    have hm := (div_lt_iff₀ kn).mp hmean
    have sub : {ω | q * ((k + 1 : ℕ) : ℝ) ≤ globalScore μ δ Z (k + 1) ω} ⊆
        {ω | ε * ((k + 1 : ℕ) : ℝ) ≤ |globalScore μ δ Z (k + 1) ω - E (k + 1)|} := by
      intro ω h
      change q * ((k + 1 : ℕ) : ℝ) ≤ _ at h
      change ε * ((k + 1 : ℕ) : ℝ) ≤ _
      push_cast at h ⊢
      apply le_trans _ (le_abs_self _)
      have eq : q = a + ε + ε := by dsimp [ε]; ring
      rw [eq] at h; linarith only [h, hm]
    have est := ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono sub).trans
      (globalScore_deviation_le P Z hZ μ δ hμ hδ ε he (k + 1)))
    change p (k + 1) ≤ 2 * Real.exp (-c * ((k + 1 : ℕ) : ℝ)) at est
    have logBound := Real.log_le_log (facts.1 k) est
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at logBound
    push_cast at logBound
    field_simp; linarith only [logBound]
  have zero := (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)).comp (tendsto_add_atTop_nat 1)
  have lowerLim : Tendsto (fun k : ℕ => c - Real.log 2 / (k + 1)) atTop (𝓝 c) := by
    simpa only [Function.comp_def, Pi.sub_apply, Nat.cast_add, Nat.cast_one, sub_zero] using
      (tendsto_const_nhds (x := c)).sub zero
  exact hc.trans_le (le_of_tendsto_of_tendsto lowerLim lim bound)

end WantedExt.Biology.ComputationalBiology.AlignmentScorePhaseTransitionWanted
