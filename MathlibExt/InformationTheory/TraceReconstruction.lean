/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Binary deletion traces and sample budgets

A binary word has length `n`. Each position survives independently with probability `1 - q`,
where `q` is the deletion probability. A trace exposes only the retained symbols in increasing
position order. A randomized estimator receives a tuple of traces of the same word and returns
an arbitrary probability distribution on words of length `n`.

The sample budget is the infimum, in `ℝ≥0∞`, of the natural sample counts at which a single
estimator attains the prescribed success probability on every hidden word. In particular,
the empty set of sufficient budgets has infimum `∞`.

## Reference

* *Quantitative lower bounds for trace reconstruction*, fixed-length deletion experiment and
  sample complexity. See `lean/ComparatorChallenges/TraceReconstruction.lean`, lines 10–53,
  in OpenAI's `math` repository at revision `3344da59991ed94f9ba711217b29c1d760badfa6`.
-/

public section

open scoped BigOperators ENNReal NNReal

namespace MathlibExt.InformationTheory.TraceReconstruction

/-- The list of symbols retained by `keep`, in the order of their positions in `word`.
No positions are returned. -/
@[expose] def traceOfMask {n : ℕ} (word keep : Fin n → Bool) : List Bool :=
  (List.finRange n).filterMap fun i => if keep i then some (word i) else none

/-- A trace has at most as many symbols as the input word. -/
theorem length_traceOfMask_le {n : ℕ} (word keep : Fin n → Bool) :
    (traceOfMask word keep).length ≤ n := by
  simpa only [traceOfMask, List.length_finRange] using
    List.length_filterMap_le (l := List.finRange n)
      (f := fun i => if keep i then some (word i) else none)

private noncomputable def independent {ι α : Type*} [Fintype ι] [Fintype α]
    (p : PMF α) : PMF (ι → α) := by
  classical
  refine PMF.ofFintype (fun a => ∏ i, p (a i)) ?_
  rw [← Fintype.prod_sum (fun (_ : ι) (a : α) => p a)]
  have hp : ∑ a, p a = 1 := by simpa only [tsum_fintype] using p.tsum_coe
  simp only [hp, Finset.prod_const_one]

private noncomputable def retentionBit (q : ℝ≥0) (hq : q ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => ((cond b (1 - q) q : ℝ≥0) : ℝ≥0∞)) (by
    have h : (q : ℝ≥0∞) ≤ 1 := by exact_mod_cast hq
    simp [tsub_add_cancel_of_le h])

/-- Independent retention masks of length `n`; the value `true` means retain, with probability
`1 - q`, whereas `false` means delete, with probability `q`. -/
noncomputable def maskLaw (n : ℕ) (q : ℝ≥0) (hq : q ≤ 1) : PMF (Fin n → Bool) :=
  independent (retentionBit q hq)

/-- The probability of a mask is the product of its individual retention or deletion weights. -/
theorem maskLaw_apply (n : ℕ) (q : ℝ≥0) (hq : q ≤ 1) (keep : Fin n → Bool) :
    maskLaw n q hq keep = ∏ i, ((cond (keep i) (1 - q) q : ℝ≥0) : ℝ≥0∞) := by
  simp only [maskLaw, independent, PMF.ofFintype_apply, retentionBit]

/-- The law of one deletion trace of a fixed word, as a distribution on lists of symbols. -/
noncomputable def traceLaw {n : ℕ} (q : ℝ≥0) (hq : q ≤ 1) (word : Fin n → Bool) :
    PMF (List Bool) :=
  (maskLaw n q hq).map (traceOfMask word)

/-- The law of `m` independent traces of the same hidden word. Witness masks are pushed forward
and are not part of the observed sample. -/
noncomputable def traceExperiment {n : ℕ} (m : ℕ) (q : ℝ≥0) (hq : q ≤ 1)
    (word : Fin n → Bool) : PMF (Fin m → List Bool) :=
  (independent (ι := Fin m) (maskLaw n q hq)).map fun masks j => traceOfMask word (masks j)

/-- The probability of an observed tuple sums the probabilities of all independent tuples of
masks that could produce it. Distinct mask tuples with the same output are counted together. -/
theorem traceExperiment_apply {n : ℕ} (m : ℕ) (q : ℝ≥0) (hq : q ≤ 1)
    (word : Fin n → Bool) (z : Fin m → List Bool) :
    traceExperiment m q hq word z = ∑ masks : Fin m → Fin n → Bool,
      if z = (fun j => traceOfMask word (masks j)) then
        ∏ j, maskLaw n q hq (masks j) else 0 := by
  classical
  simp only [traceExperiment, PMF.map_apply, independent, PMF.ofFintype_apply, tsum_fintype]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : z = fun j => traceOfMask word (a j) <;> simp only [ha, ite_true, ite_false]

/-- A randomized estimator sees only the traces and returns a probability law on length-`n`
binary words. -/
abbrev Estimator (n m : ℕ) := (Fin m → List Bool) → PMF (Fin n → Bool)

/-- Probability that the estimator reports the hidden word on an independent sample of `m`
traces. The `bind` averages the estimator's conditional law over the trace experiment. -/
@[expose] noncomputable def reconstructionSuccess {n m : ℕ} (q : ℝ≥0) (hq : q ≤ 1)
    (estimate : Estimator n m) (word : Fin n → Bool) : ℝ≥0∞ :=
  ((traceExperiment m q hq word).bind estimate) word

/-- A budget is sufficient when one fixed randomized estimator has success at least `s` on
every hidden word of length `n`. -/
@[expose] def SufficientBudget (n : ℕ) (q : ℝ≥0) (hq : q ≤ 1) (s : ℝ≥0∞) (m : ℕ) : Prop :=
  ∃ estimate : Estimator n m, ∀ word, s ≤ reconstructionSuccess q hq estimate word

/-- The infimum of sufficient natural budgets, with value `∞` if none is sufficient. -/
@[expose] noncomputable def sampleComplexity (n : ℕ) (q : ℝ≥0) (hq : q ≤ 1)
    (s : ℝ≥0∞) : ℝ≥0∞ :=
  sInf {k | ∃ m : ℕ, SufficientBudget n q hq s m ∧ k = (m : ℝ≥0∞)}

/-- Raising the required success probability cannot decrease the sample complexity. -/
theorem sampleComplexity_mono (n : ℕ) (q : ℝ≥0) (hq : q ≤ 1) :
    Monotone (sampleComplexity n q hq) := by
  intro s t hst
  apply sInf_le_sInf
  rintro k ⟨m, ⟨A, hA⟩, rfl⟩
  exact ⟨m, ⟨A, fun word => hst.trans (hA word)⟩, rfl⟩

/-- A zero success threshold already admits the zero-sample estimator. -/
theorem sampleComplexity_zero (n : ℕ) (q : ℝ≥0) (hq : q ≤ 1) :
    sampleComplexity n q hq 0 = 0 := by
  refine le_antisymm (sInf_le ?_) bot_le
  exact ⟨0, ⟨fun _ => PMF.pure (fun _ => false), fun _ => zero_le⟩, by simp⟩

private theorem independent_pure {ι α : Type*} [Fintype ι] [Fintype α] (a : α) :
    independent (ι := ι) (PMF.pure a) = PMF.pure (fun _ => a) := by
  classical
  refine PMF.ext fun y => ?_
  by_cases hy : y = fun _ => a
  · subst y
    simp [independent, PMF.pure_apply]
  · have hex : ∃ i, y i ≠ a := by simpa only [funext_iff, not_forall] using hy
    obtain ⟨i, hi⟩ := hex
    rw [independent, PMF.ofFintype_apply]
    have hz : (PMF.pure a) (y i) = 0 := PMF.pure_apply_of_ne _ _ hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz]
    simp [PMF.pure_apply, hy]

private theorem retentionBit_zero (h : (0 : ℝ≥0) ≤ 1) :
    retentionBit 0 h = PMF.pure true := by
  refine PMF.ext fun b => ?_
  cases b <;> simp [retentionBit, PMF.pure_apply]

private theorem retentionBit_one (h : (1 : ℝ≥0) ≤ 1) :
    retentionBit 1 h = PMF.pure false := by
  refine PMF.ext fun b => ?_
  cases b <;> simp [retentionBit, PMF.pure_apply]

/-- With no deletion, the unique possible trace is the complete input word in order. -/
theorem traceLaw_zero {n : ℕ} (word : Fin n → Bool) (h : (0 : ℝ≥0) ≤ 1) :
    traceLaw 0 h word = PMF.pure ((List.finRange n).map word) := by
  rw [traceLaw, maskLaw, retentionBit_zero, independent_pure, PMF.pure_map]
  simp [traceOfMask]

/-- With certain deletion, the unique possible trace is the empty list. -/
theorem traceLaw_one {n : ℕ} (word : Fin n → Bool) :
    traceLaw 1 le_rfl word = PMF.pure [] := by
  rw [traceLaw, maskLaw, retentionBit_one, independent_pure, PMF.pure_map]
  simp [traceOfMask]

/-- With certain deletion, the entire observation consists of `m` empty traces. -/
theorem traceExperiment_one {n : ℕ} (m : ℕ) (word : Fin n → Bool) :
    traceExperiment m 1 le_rfl word = PMF.pure (fun _ => []) := by
  rw [traceExperiment, maskLaw, retentionBit_one, independent_pure, independent_pure,
    PMF.pure_map]
  simp [traceOfMask]

end MathlibExt.InformationTheory.TraceReconstruction
