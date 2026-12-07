/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.MaxCutConditionalProbability
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Weighted MAX-CUT as a random variable: tests

* The triangle under the fair law: the mean cut weight is `3 / 2`, a quarter of the optimum
  `2` above half of it. Given `x 0 = x 1 = false`, an event of probability `1 / 4`, the
  conditional mean is `1`.
* Fair but equal bits: every marginal is fair, yet the mean cut weight of an edge is `0`, not
  `1 / 2`. Pairwise independence cannot be dropped from `integral_cutWeight_of_pairwise`.
* Correlated copies: two copies of one fair bit have an average that is always `1 / 2` away from
  its mean, so the probability of that deviation is `1`, more than the Hoeffding bound
  `2 exp (-1)` for two independent copies. Independence cannot be dropped from Hoeffding's
  inequality.
* Eight independent fair runs on the triangle all cut nothing with probability at most
  `exp (-4)`.
* Linearity is a sum: on the triangle each edge is cut with probability `1 / 2` and the mean is
  the sum `3 / 2` over its three edges.
* Counterexamples to dropping sign or mean assumptions. One fair run on a unit edge at `t = -1`
  cuts at most `1 / 2 - t` with probability `1 > exp (-2)`. With edges of weights `2` and `-1`,
  total weight `1`, a fair run cuts `-1 = 1 / 2 - 3 / 2` with probability `1 / 4 > exp (-9 / 2)`.
  Two independent constant runs on a unit edge cut nothing, so they cut at most `1 / 2 - 1 / 2`
  with probability `1 > exp (-1)`: independence without the mean condition is not enough.
* The closed-form score names the fair law: with nothing fixed a unit edge scores `1 / 2`, while
  the law concentrated on the constant assignment gives it expected cut weight `0`.
* On an infinite type the uniform law on `Set.univ` is the zero measure, which is why
  `fairLaw` is defined only for finite types.
-/

namespace Cslib.Algorithms.Lean.MaxCut

open MeasureTheory ProbabilityTheory Real MathlibExt.Probability.Combinatorics.RandomSubset

/-! ### The triangle under the fair law -/

lemma totalWeight_triangle : totalWeight (⊤ : SimpleGraph (Fin 3)) (fun _ => (1 : ℝ)) = 3 := by
  rw [totalWeight, Finset.sum_const, nsmul_one,
    show (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 by decide]
  norm_num

lemma totalWeight_edge : totalWeight (⊤ : SimpleGraph (Fin 2)) (fun _ => (1 : ℝ)) = 1 := by
  rw [totalWeight, Finset.sum_const, nsmul_one,
    show (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 by decide]
  norm_num

/-- The expected cut weight of the triangle is `3 / 2`. -/
example : ∫ x, cutWeight (⊤ : SimpleGraph (Fin 3)) (fun _ => (1 : ℝ)) x ∂fairLaw (Fin 3) =
    3 / 2 := by
  rw [integral_cutWeight_fairLaw, totalWeight_triangle]

/-- Each vertex bit of the fair law is fair. -/
example : (fairLaw (Fin 3)).real {x | x 0 = true} = 1 / 2 :=
  fairLaw_real_eval_eq_true 0

/-! ### Conditioning on the fixed bits -/

/-- Given `x 0 = x 1 = false`, two of the eight assignments remain, an event of probability
`1 / 4`. -/
example : (fairLaw (Fin 3)).real
    (completions ![some false, some false, none] : Set (Fin 3 → Bool)) = 1 / 4 := by
  rw [fairLaw_real_completions,
    show (completions ![some false, some false, none]).card = 2 by decide]
  norm_num

/-- The conditional expected cut weight of the triangle given `x 0 = x 1 = false` is `1`: the edge
`s(0, 1)` is uncut and the other two are cut with conditional probability `1 / 2`. -/
example : ∫ x, cutWeight (⊤ : SimpleGraph (Fin 3)) (fun _ => (1 : ℝ)) x
      ∂(fairLaw (Fin 3))[|{x | ∀ v d, ![some false, some false, none] v = some d → x v = d}] =
    1 := by
  rw [← cutScore_eq_integral_cond, cutScore,
    show (⊤ : SimpleGraph (Fin 3)).edgeFinset = {s(0, 1), s(0, 2), s(1, 2)} by decide]
  simp [pairScore]
  norm_num

/-! ### Fair but equal bits -/

/-- A fair coin. -/
noncomputable abbrev coin : Measure Bool := uniformOn Set.univ

lemma coin_real_true : coin.real {ω | ω = true} = 1 / 2 := by
  rw [measureReal_def, show {ω : Bool | ω = true} = {true} by rfl, uniformOn_univ]
  simp

/-- Both endpoints copy one fair coin: each bit is fair... -/
example : ∀ v : Fin 2, coin.real {ω | (fun (_ : Fin 2) (ω : Bool) => ω) v ω = true} = 1 / 2 :=
  fun _ => coin_real_true

/-- ...but the edge is never cut, so the mean cut weight is `0`, not half the total weight. -/
example : ∫ ω, cutWeight (⊤ : SimpleGraph (Fin 2)) (fun _ => (1 : ℝ)) (fun _ => ω) ∂coin = 0 :=
  integral_cutWeight_const _

example : totalWeight (⊤ : SimpleGraph (Fin 2)) (fun _ => (1 : ℝ)) / 2 ≠ 0 := by
  rw [totalWeight_edge]
  norm_num

/-- So fair marginals alone do not give the mean `(∑ w) / 2`. -/
example : ¬ ∀ X : Fin 2 → Bool → Bool, (∀ v, Measurable (X v)) →
    (∀ v, coin.real {ω | X v ω = true} = 1 / 2) →
    ∫ ω, cutWeight (⊤ : SimpleGraph (Fin 2)) (fun _ => (1 : ℝ)) (fun v => X v ω) ∂coin =
      totalWeight (⊤ : SimpleGraph (Fin 2)) (fun _ => (1 : ℝ)) / 2 := by
  intro h
  have h1 := h (fun _ ω => ω) (fun _ => measurable_id) (fun _ => coin_real_true)
  rw [integral_cutWeight_const, totalWeight_edge] at h1
  norm_num at h1

/-! ### Correlated copies break Hoeffding's bound -/

/-- Two copies of the same fair bit. -/
noncomputable abbrev copies : Fin 2 → Bool → ℝ := fun _ ω => if ω then 1 else 0

lemma integral_copies (i : Fin 2) : ∫ ω, copies i ω ∂coin = 1 / 2 := by
  rw [integral_fintype Integrable.of_finite]
  simp [measureReal_def, uniformOn_univ]

/-- The average of the two copies is always `1 / 2` away from its mean. -/
lemma measureReal_copies_deviation :
    coin.real {ω | 1 / 2 ≤
      |(1 / 2 : ℝ) * ∑ i, copies i ω - (1 / 2 : ℝ) * ∑ i, ∫ ω, copies i ω ∂coin|} = 1 := by
  simp only [integral_copies]
  have h : {ω : Bool | 1 / 2 ≤ |(1 / 2 : ℝ) * ∑ i, copies i ω - (1 / 2 : ℝ) * ∑ _i : Fin 2,
      (1 / 2 : ℝ)|} = Set.univ := by
    ext ω
    cases ω <;> norm_num [copies, Fin.sum_univ_two, abs_of_nonneg, abs_of_nonpos]
  rw [h, probReal_univ]

lemma two_mul_exp_neg_one_lt_one : 2 * exp (-1) < 1 := by
  have h := exp_one_gt_d9
  rw [exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos 1)]
  linarith

/-- The Hoeffding bound for two independent `[0, 1]` variables at deviation `1 / 2` would be
`2 exp (-1) < 1`; the correlated copies exceed it. -/
example : ¬ coin.real {ω | 1 / 2 ≤ |(1 / 2 : ℝ) * ∑ i, copies i ω -
      (1 / 2 : ℝ) * ∑ i, ∫ ω, copies i ω ∂coin|} ≤
    2 * exp (-2 * (2 : ℕ) * (1 / 2 : ℝ) ^ 2 / (1 - 0) ^ 2) := by
  rw [measureReal_copies_deviation]
  norm_num
  linarith [two_mul_exp_neg_one_lt_one]

/-! ### Independent repetitions on the triangle -/

/-- Eight independent uniform runs on the triangle all cut nothing with probability at most
`exp (-4)`. -/
example : (Measure.pi fun _ : Fin 8 => fairLaw (Fin 3)).real
    {ω | ∀ i, cutWeight (⊤ : SimpleGraph (Fin 3)) (fun _ => (1 : ℝ)) (ω i) ≤ 0} ≤ exp (-4) := by
  have h := measureReal_fairRuns_forall_cutWeight_le_le (G := (⊤ : SimpleGraph (Fin 3)))
    (w := fun _ => (1 : ℝ)) (k := 8) (by norm_num) (fun _ _ => zero_le_one)
    (t := 3 / 2) (by norm_num)
  rw [totalWeight_triangle] at h
  norm_num at h
  exact h

/-! ### Linearity is a sum over the edges -/

/-- Under the fair law each edge of the triangle, here `s(0, 1)`, is cut with probability
`1 / 2`. -/
example : (fairLaw (Fin 3)).real {x | cutsEdge x s(0, 1)} = 1 / 2 := by
  have h := measureReal_ne_eq_half (P := fairLaw (Fin 3)) (measurable_pi_apply 0)
    (measurable_pi_apply 1) (iIndepFun_fairLaw.indepFun (by decide)) (fairLaw_real_eval_eq_true 0)
  rw [← h]
  congr 1
  ext x
  simp

/-- Linearity gives the mean as a sum over the edges of the weight times the probability that the
edge is cut... -/
example : ∫ x, cutWeight (⊤ : SimpleGraph (Fin 3)) (fun _ => (1 : ℝ)) x ∂fairLaw (Fin 3) =
    ∑ e ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset,
      (1 : ℝ) * (fairLaw (Fin 3)).real {x | cutsEdge (fun v => x v) e} :=
  integral_cutWeight _ _ (X := fun v (x : Fin 3 → Bool) => x v) fun v => measurable_pi_apply v

/-- ...and on the triangle each of the three terms is `1 / 2`, so the sum is `3 / 2`, not a single
term `1 / 2`. -/
example : ∑ e ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset,
      (1 : ℝ) * (fairLaw (Fin 3)).real {x | cutsEdge (fun v => x v) e} = 3 / 2 := by
  have hterm : ∀ e ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset,
      (1 : ℝ) * (fairLaw (Fin 3)).real {x | cutsEdge (fun v => x v) e} = 1 / 2 := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := (⊤ : SimpleGraph (Fin 3)).ne_of_adj (SimpleGraph.mem_edgeFinset.1 he)
      have h := measureReal_ne_eq_half (P := fairLaw (Fin 3)) (measurable_pi_apply a)
        (measurable_pi_apply b) (iIndepFun_fairLaw.indepFun hab) (fairLaw_real_eval_eq_true a)
      rw [one_mul, ← h]
      congr 1
      ext x
      simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const,
    show (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 by decide]
  norm_num

/-! ### Counterexamples when hypotheses of the repetition bounds are dropped -/

/-- `t ≥ 0` is needed: one fair run on a unit edge always cuts at most `1 / 2 - (-1)`, an event
of probability `1`, which exceeds `exp (-2 · 1 · (-1)² / 1²) = exp (-2)`. -/
example : ¬ (Measure.pi fun _ : Fin 1 => fairLaw (Fin 2)).real
      {ω | ∀ i, cutWeight (⊤ : SimpleGraph (Fin 2)) (fun _ => (1 : ℝ)) (ω i) ≤
        totalWeight (⊤ : SimpleGraph (Fin 2)) (fun _ => (1 : ℝ)) / 2 - (-1)} ≤
      exp (-2 * (1 : ℕ) * (-1 : ℝ) ^ 2 /
        totalWeight (⊤ : SimpleGraph (Fin 2)) (fun _ => (1 : ℝ)) ^ 2) := by
  have hset : {ω : Fin 1 → Fin 2 → Bool | ∀ i, cutWeight (⊤ : SimpleGraph (Fin 2))
      (fun _ => (1 : ℝ)) (ω i) ≤ totalWeight (⊤ : SimpleGraph (Fin 2)) (fun _ => (1 : ℝ)) / 2 -
        (-1)} = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, totalWeight_edge]
    intro i
    have := cutWeight_le_totalWeight (G := (⊤ : SimpleGraph (Fin 2))) (w := fun _ => (1 : ℝ))
      (fun _ _ => zero_le_one) (ω i)
    rw [totalWeight_edge] at this
    linarith
  rw [hset, probReal_univ, totalWeight_edge, not_le]
  norm_num

/-- Two disjoint edges `s(0, 1)` and `s(2, 3)` on four vertices. -/
def twoEdges : SimpleGraph (Fin 4) where
  Adj a b := (a.val, b.val) ∈ [(0, 1), (1, 0), (2, 3), (3, 2)]
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel twoEdges.Adj := fun a b =>
  inferInstanceAs (Decidable ((a.val, b.val) ∈ [(0, 1), (1, 0), (2, 3), (3, 2)]))

/-- Weight `2` on `s(0, 1)` and `-1` elsewhere, so `-1` on `s(2, 3)`. -/
noncomputable def mixedW : Sym2 (Fin 4) → ℝ := fun e => if e = s(0, 1) then 2 else -1

lemma twoEdges_edgeFinset : twoEdges.edgeFinset = {s(0, 1), s(2, 3)} := by decide

lemma totalWeight_mixed : totalWeight twoEdges mixedW = 1 := by
  rw [totalWeight, twoEdges_edgeFinset, Finset.sum_pair (by decide)]
  norm_num [mixedW]

lemma cutWeight_mixed (x : Fin 4 → Bool) :
    cutWeight twoEdges mixedW x =
      (if x 0 ≠ x 1 then 2 else 0) + (if x 2 ≠ x 3 then -1 else 0) := by
  rw [cutWeight, twoEdges_edgeFinset, Finset.sum_pair (by decide)]
  simp [mixedW]

/-- Nonnegative weights are needed: with weights `2` and `-1`, total weight `1`, a fair run cuts
at most `1 / 2 - 3 / 2 = -1` exactly when `x 0 = x 1` and `x 2 ≠ x 3`, with probability `1 / 4`,
which exceeds `exp (-2 · 1 · (3 / 2)² / 1²) = exp (-9 / 2)`. -/
example : ¬ (Measure.pi fun _ : Fin 1 => fairLaw (Fin 4)).real
      {ω | ∀ i, cutWeight twoEdges mixedW (ω i) ≤ totalWeight twoEdges mixedW / 2 - 3 / 2} ≤
      exp (-2 * (1 : ℕ) * (3 / 2 : ℝ) ^ 2 / totalWeight twoEdges mixedW ^ 2) := by
  have hpre : {ω : Fin 1 → Fin 4 → Bool | ∀ i, cutWeight twoEdges mixedW (ω i) ≤
      totalWeight twoEdges mixedW / 2 - 3 / 2} =
      Function.eval 0 ⁻¹' ((Finset.univ.filter fun x : Fin 4 → Bool => x 0 = x 1 ∧ x 2 ≠ x 3 :
        Finset (Fin 4 → Bool)) : Set (Fin 4 → Bool)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.eval, Finset.coe_filter,
      Finset.mem_univ, true_and, totalWeight_mixed, cutWeight_mixed]
    constructor
    · intro h
      have h0 := h 0
      by_cases ha : ω 0 0 = ω 0 1 <;> by_cases hb : ω 0 2 = ω 0 3 <;> simp [ha, hb] at h0 ⊢ <;>
        norm_num at h0
    · rintro ⟨ha, hb⟩ i
      rw [Subsingleton.elim i 0]
      simp [ha, hb]
      norm_num
  have hprob : (Measure.pi fun _ : Fin 1 => fairLaw (Fin 4)).real
      {ω | ∀ i, cutWeight twoEdges mixedW (ω i) ≤ totalWeight twoEdges mixedW / 2 - 3 / 2} =
      1 / 4 := by
    rw [hpre, measureReal_def, (measurePreserving_eval (fun _ : Fin 1 => fairLaw (Fin 4)) 0
      ).measure_preimage (Finset.measurableSet _).nullMeasurableSet, fairLaw_eq_uniformOn,
      uniformOn_univ, Measure.count_apply_finset,
      show (Finset.univ.filter fun x : Fin 4 → Bool => x 0 = x 1 ∧ x 2 ≠ x 3).card = 4 by decide]
    simp
    norm_num
  rw [hprob, totalWeight_mixed, not_le]
  have := add_one_le_exp (9 / 2 : ℝ)
  have h : exp (-(9 / 2 : ℝ)) < 1 / 4 := by
    rw [exp_neg, inv_lt_comm₀ (exp_pos _) (by norm_num)]
    linarith
  convert h using 2
  norm_num

/-- Two runs that are constant: functions of independent coordinates, hence independent. -/
def constRuns : Fin 2 → (Fin 2 → Fin 2 → Bool) → Fin 2 → Bool := fun _ _ _ => false

lemma constRuns_apply (i : Fin 2) (ω : Fin 2 → Fin 2 → Bool) :
    constRuns i ω = fun _ => false := rfl

lemma iIndepFun_constRuns :
    iIndepFun constRuns (Measure.pi fun _ : Fin 2 => fairLaw (Fin 2)) :=
  (iIndepFun_pi (X := fun _ => id) fun _ => measurable_id.aemeasurable).comp
    (fun _ _ _ => false) fun _ => measurable_const

/-- The mean condition is needed: the independent constant runs have expected cut weight `0`,
not `1 / 2`, so both cut at most `1 / 2 - 1 / 2` with probability `1`, which exceeds
`exp (-2 · 2 · (1 / 2)² / 1²) = exp (-1)`. -/
example : ¬ (Measure.pi fun _ : Fin 2 => fairLaw (Fin 2)).real
      {ω | ∀ i, cutWeight (⊤ : SimpleGraph (Fin 2)) (fun _ => (1 : ℝ)) (constRuns i ω) ≤
        totalWeight (⊤ : SimpleGraph (Fin 2)) (fun _ => (1 : ℝ)) / 2 - 1 / 2} ≤
      exp (-2 * (2 : ℕ) * (1 / 2 : ℝ) ^ 2 /
        totalWeight (⊤ : SimpleGraph (Fin 2)) (fun _ => (1 : ℝ)) ^ 2) := by
  have hset : {ω : Fin 2 → Fin 2 → Bool | ∀ i, cutWeight (⊤ : SimpleGraph (Fin 2))
      (fun _ => (1 : ℝ)) (constRuns i ω) ≤
        totalWeight (⊤ : SimpleGraph (Fin 2)) (fun _ => (1 : ℝ)) / 2 - 1 / 2} = Set.univ := by
    ext ω
    simp [constRuns_apply, cutWeight_const, totalWeight_edge]
  rw [hset, probReal_univ, totalWeight_edge, not_le]
  have := add_one_le_exp (1 : ℝ)
  have h : exp (-1) < 1 := by
    rw [exp_neg, inv_lt_one₀ (exp_pos _)]
    linarith
  convert h using 2
  norm_num

/-- The constant runs indeed miss the mean condition. -/
example (i : Fin 2) : ∫ ω, cutWeight (⊤ : SimpleGraph (Fin 2)) (fun _ => (1 : ℝ)) (constRuns i ω)
    ∂(Measure.pi fun _ : Fin 2 => fairLaw (Fin 2)) ≠
      totalWeight (⊤ : SimpleGraph (Fin 2)) (fun _ => (1 : ℝ)) / 2 := by
  simp [constRuns_apply, cutWeight_const, totalWeight_edge]

/-! ### The conditional expected cut weight depends on the assignment law -/

/-- With nothing fixed, a unit edge scores `1 / 2`... -/
example : cutScore (⊤ : SimpleGraph (Fin 2)) (fun _ => (1 : ℝ)) (fun _ => none) = 1 / 2 := by
  rw [cutScore_none, totalWeight_edge]

/-- ...but under the law concentrated on a constant assignment its expected cut weight is `0`. -/
example : ∫ x, cutWeight (⊤ : SimpleGraph (Fin 2)) (fun _ => (1 : ℝ)) x
    ∂Measure.dirac (fun _ : Fin 2 => false) = 0 := by
  rw [integral_dirac, cutWeight_const]

/-! ### Why the fair law needs a finite type -/

/-- On an infinite type the uniform law on all assignments is the zero measure. -/
example : uniformOn (Set.univ : Set (ℕ → Bool)) = 0 := by
  rw [uniformOn_eq_zero' MeasurableSet.univ]
  exact Or.inl Set.infinite_univ

end Cslib.Algorithms.Lean.MaxCut
