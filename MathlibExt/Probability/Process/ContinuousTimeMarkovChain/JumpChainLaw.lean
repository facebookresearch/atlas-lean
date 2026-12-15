/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Path

/-!
# The law of the jump chain of a finite continuous-time Markov chain

For a rate matrix `Q` on a finite state space `ι`, the path process of
`MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Path` jumps along the jump chain
`Y 0 = i`, `Y (n + 1) = ξ n (Y n)` (`ctmcJumpChain`), driven by i.i.d. steps of law
`ctmcInputMeasure hQ`. This file identifies the law of the jump chain: the first `k + 1` states
`[Y 0, …, Y k]` (`ctmcJumpPrefix`) have the law `ctmcJumpPath hQ k i` of the discrete-time Markov
chain with transition probabilities the jump matrix `Π` of `Q` (`ctmcJumpPMF`), which is built
by its first-step decomposition: the chain started at `i` moves to `j` with probability `Π i j`
and then runs from `j` (`ctmcJumpPath_succ`). The proof splits the first step off the step
sequence (`ctmc_map_first`), whose random map sends `i` to `j` with probability `Π i j`.

## Main definitions

* `ProbabilityTheory.ctmcJumpPath hQ k i`: the law of the first `k` jumps of the discrete-time
  chain with transition probabilities `Π`, as the list of the `k + 1` states it visits.
* `ProbabilityTheory.ctmcJumpPrefix i ω k`: the list `[Y 0, …, Y k]` of the first `k + 1` states
  of the jump chain driven by `ω`.

## Main results

* `ProbabilityTheory.ctmcInputMeasure_ctmcJumpPrefix_eq`: `P(ctmcJumpPrefix i · k = l)` is the
  mass of `l` under `ctmcJumpPath hQ k i`.
* `ProbabilityTheory.map_ctmcInputMeasure_comp_ctmcJumpPrefix`: the law of any function, with
  values in a countable discrete space, of the first `k + 1` states of the jump chain, which is
  measurable (`ProbabilityTheory.measurable_comp_ctmcJumpPrefix`).

## References

* J. R. Norris, *Markov Chains*, Cambridge University Press (1997), §2.6.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℝ}

/-- The law of the first `k` jumps of the discrete-time Markov chain started at `i` whose
transition probabilities are the jump matrix `Π` of `Q` (`IsRateMatrix.ctmcJumpPMF`): the list
`[i, Y 1, …, Y k]` of the states it visits. -/
noncomputable def ctmcJumpPath (hQ : IsRateMatrix Q) : ℕ → ι → PMF (List ι)
  | 0, i => PMF.pure [i]
  | k + 1, i => (hQ.ctmcJumpPMF i).bind fun j ↦ (ctmcJumpPath hQ k j).map (List.cons i)

/-- **First-step decomposition**: the chain started at `i` jumps to `j` with probability `Π i j`
and then runs from `j`. -/
theorem ctmcJumpPath_succ (hQ : IsRateMatrix Q) (k : ℕ) (i : ι) :
    ctmcJumpPath hQ (k + 1) i =
      (hQ.ctmcJumpPMF i).bind fun j ↦ (ctmcJumpPath hQ k j).map (List.cons i) :=
  rfl

/-- **Lists charged by the jump-prefix law.** Let `Q` be a rate matrix on a finite type `ι`, with
jump matrix `Π` (`ctmcJumpMatrix Q`). If a list `l` has positive probability under the law of the
first `k` jumps of the jump chain started at `i` (`ctmcJumpPath hQ k i`), then `l` has `k + 1`
entries, its first entry is `i`, and `Π a b ≠ 0` for every two consecutive entries `a, b` of `l`.

Source: derived here, by induction on `k` from the first-step decomposition `ctmcJumpPath_succ`. -/
theorem chain'_of_ctmcJumpPath_ne_zero (hQ : IsRateMatrix Q) {k : ℕ} {i : ι} {l : List ι}
    (h : ctmcJumpPath hQ k i l ≠ 0) :
    l.length = k + 1 ∧ l.head? = some i ∧ l.IsChain fun a b => ctmcJumpMatrix Q a b ≠ 0 := by
  induction k generalizing i l with
  | zero =>
    have hl : l = [i] := by
      by_contra hne
      exact h (by simp [ctmcJumpPath, PMF.pure_apply, hne])
    subst hl
    simp
  | succ k ih =>
    rw [← PMF.mem_support_iff, ctmcJumpPath_succ, PMF.mem_support_bind_iff] at h
    obtain ⟨j, hj, hl⟩ := h
    rw [PMF.mem_support_map_iff] at hl
    obtain ⟨l', hl', rfl⟩ := hl
    obtain ⟨hlen, hhead, hchain⟩ := ih ((PMF.mem_support_iff _ _).mp hl')
    have hJ : ctmcJumpMatrix Q i j ≠ 0 := by
      intro h0
      apply (PMF.mem_support_iff _ _).mp hj
      simp [IsRateMatrix.ctmcJumpPMF, h0]
    refine ⟨by simp [hlen], by simp, ?_⟩
    rcases l' with _ | ⟨a, l''⟩
    · simp at hlen
    · simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      exact List.IsChain.cons_cons hJ hchain

/-- The list `[Y 0, …, Y k]` of the first `k + 1` states of the jump chain started at `i` and
driven by the steps `ω`. -/
def ctmcJumpPrefix (i : ι) (ω : ℕ → (ι → ι) × ℝ) (k : ℕ) : List ι :=
  (List.range (k + 1)).map (ctmcJumpChain i ω)

omit [Fintype ι] [DecidableEq ι] in
/-- The first state of the prefix is `i`, and the rest is the prefix after the first jump. -/
theorem ctmcJumpPrefix_succ (i : ι) (ω : ℕ → (ι → ι) × ℝ) (k : ℕ) :
    ctmcJumpPrefix i ω (k + 1) = i :: ctmcJumpPrefix ((ω 0).1 i) (ctmcShift 1 ω) k := by
  rw [ctmcJumpPrefix, List.range_succ_eq_map, List.map_cons, List.map_map, ctmcJumpPrefix]
  congr 1
  refine List.map_congr_left fun m _ ↦ ?_
  simp only [Function.comp_apply]
  rw [show (ω 0).1 i = ctmcJumpChain i ω 1 from rfl, ctmcJumpChain_shift, add_comm]

variable [MeasurableSpace ι] [DiscreteMeasurableSpace ι]

omit [Fintype ι] [DecidableEq ι] in
/-- For a finite state space with the discrete σ-algebra, the event that the first `k + 1` states
of the jump chain are a given list is measurable. -/
theorem measurableSet_ctmcJumpPrefix_eq [Finite ι] (i : ι) (k : ℕ) (l : List ι) :
    MeasurableSet {ω | ctmcJumpPrefix i ω k = l} := by
  by_cases hl : l.length = k + 1
  · have : {ω | ctmcJumpPrefix i ω k = l} =
        ⋂ m : Fin (k + 1), {ω | ctmcJumpChain i ω m = l[m.1]'(by have := m.2; omega)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, ctmcJumpPrefix]
      constructor
      · rintro rfl m
        simp
      · intro h
        refine List.ext_getElem (by simp [hl]) fun m h1 h2 ↦ ?_
        simp only [List.length_map, List.length_range] at h1
        simpa using h ⟨m, h1⟩
    rw [this]
    exact MeasurableSet.iInter fun m ↦
      measurable_ctmcJumpChain i m (measurableSet_singleton _)
  · have : {ω | ctmcJumpPrefix i ω k = l} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      apply hl
      rw [← h, ctmcJumpPrefix, List.length_map, List.length_range]
    rw [this]
    exact MeasurableSet.empty

/-- For a rate matrix `Q` on a finite state space with the discrete σ-algebra, the first
coordinate of a step sends `i` to `j` with probability `Π i j`. -/
theorem ctmcStepMeasure_apply_eq (hQ : IsRateMatrix Q) (i j : ι) :
    ctmcStepMeasure hQ {s | s.1 i = j} = hQ.ctmcJumpPMF i j := by
  have hset : {s : (ι → ι) × ℝ | s.1 i = j} =
      (Set.univ.pi (Function.update (fun _ : ι ↦ (Set.univ : Set ι)) i ({j} : Set ι))) ×ˢ
        (Set.univ : Set ℝ) := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies,
      and_true]
    constructor
    · intro h l
      by_cases hl : l = i
      · subst hl
        simp [h]
      · simp [hl]
    · intro h
      simpa using h i
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  rw [ctmcStepMeasure, hset, Measure.prod_prod, Measure.pi_pi, measure_univ, mul_one]
  rw [Finset.prod_eq_single i (fun l _ hl ↦ by simp [hl]) (by simp)]
  simp [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton j)]

/-- **The law of the jump chain**: for a rate matrix `Q` on a finite state space with the discrete
σ-algebra, the first `k + 1` states of the jump chain started at `i` form the list `l` with the
probability that the discrete-time chain with transition probabilities `Π`
(`ctmcJumpPath hQ k i`) gives to `l`. -/
theorem ctmcInputMeasure_ctmcJumpPrefix_eq (hQ : IsRateMatrix Q) (k : ℕ) (i : ι) (l : List ι) :
    ctmcInputMeasure hQ {ω | ctmcJumpPrefix i ω k = l} = ctmcJumpPath hQ k i l := by
  induction k generalizing i l with
  | zero =>
    by_cases hl : [i] = l
    · subst hl
      have : {ω | ctmcJumpPrefix i ω 0 = [i]} = Set.univ := by
        ext ω
        simp [ctmcJumpPrefix, ctmcJumpChain]
      simp [this, ctmcJumpPath]
    · have : {ω | ctmcJumpPrefix i ω 0 = l} = ∅ := by
        ext ω
        simpa [ctmcJumpPrefix, ctmcJumpChain] using hl
      rw [this, measure_empty, ctmcJumpPath, PMF.pure_apply, ite_eq_right (Ne.symm hl)]
  | succ k ih =>
    have hφ : Measurable fun ω : ℕ → (ι → ι) × ℝ ↦ (ω 0, ctmcShift 1 ω) :=
      (measurable_pi_apply 0).prodMk (Measurable.of_eval fun m ↦ measurable_pi_apply (1 + m))
    have hzero : ∀ l : List ι, (∀ l', l ≠ i :: l') →
        ctmcJumpPath hQ (k + 1) i l = 0 := by
      intro l hl
      rw [ctmcJumpPath_succ, PMF.bind_apply]
      refine tsum_eq_zero_iff.2 fun j ↦ ?_
      simp [PMF.map_apply, hl]
    by_cases hl : ∃ l', l = i :: l'
    · obtain ⟨l', rfl⟩ := hl
      set S : Set (((ι → ι) × ℝ) × (ℕ → (ι → ι) × ℝ)) :=
        {p | ctmcJumpPrefix (p.1.1 i) p.2 k = l'} with hS_def
      have hf : Measurable fun s : (ι → ι) × ℝ ↦ s.1 i :=
        (measurable_pi_apply i).comp measurable_fst
      have hS : MeasurableSet S := by
        have : S = ⋃ j : ι, {s : (ι → ι) × ℝ | s.1 i = j} ×ˢ
            {ω' | ctmcJumpPrefix j ω' k = l'} := by
          ext p
          simp [S]
        rw [this]
        refine MeasurableSet.iUnion fun j ↦ MeasurableSet.prod ?_
          (measurableSet_ctmcJumpPrefix_eq j k l')
        exact hf (measurableSet_singleton j)
      have hset : {ω | ctmcJumpPrefix i ω (k + 1) = i :: l'} =
          (fun ω ↦ (ω 0, ctmcShift 1 ω)) ⁻¹' S := by
        ext ω
        simp [S, ctmcJumpPrefix_succ]
      rw [hset, ← Measure.map_apply hφ hS, hQ.ctmc_map_first, Measure.prod_apply hS]
      simp_rw [show ∀ s : (ι → ι) × ℝ, Prod.mk s ⁻¹' S = {ω' | ctmcJumpPrefix (s.1 i) ω' k = l'}
        from fun s ↦ rfl, ih]
      rw [← lintegral_map (f := fun j ↦ ctmcJumpPath hQ k j l') Measurable.of_discrete hf,
        lintegral_fintype, ctmcJumpPath_succ, PMF.bind_apply, tsum_fintype]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [Measure.map_apply hf (measurableSet_singleton j)]
      change _ * ctmcStepMeasure hQ {s | s.1 i = j} = _
      rw [ctmcStepMeasure_apply_eq, mul_comm, PMF.map_apply, tsum_eq_single l' fun l'' hl'' ↦ ?_,
        ite_eq_left rfl]
      exact ite_eq_right (by simpa using Ne.symm hl'')
    · simp only [not_exists] at hl
      have : {ω | ctmcJumpPrefix i ω (k + 1) = l} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        exact hl _ (by rw [← h, ctmcJumpPrefix_succ])
      rw [this, measure_empty, hzero l hl]

omit [Fintype ι] [DecidableEq ι] in
/-- For a finite state space with the discrete σ-algebra, any function, with values in a
countable space with measurable singletons, of the first `k + 1` states of the jump chain is
measurable. -/
theorem measurable_comp_ctmcJumpPrefix [Finite ι] (i : ι) (k : ℕ) {β : Type*} [MeasurableSpace β]
    [MeasurableSingletonClass β] [Countable β] (F : List ι → β) :
    Measurable fun ω ↦ F (ctmcJumpPrefix i ω k) := by
  refine measurable_to_countable' fun b ↦ ?_
  have : (fun ω ↦ F (ctmcJumpPrefix i ω k)) ⁻¹' {b} =
      ⋃ l ∈ {l : List ι | F l = b}, {ω | ctmcJumpPrefix i ω k = l} := by
    ext ω
    simp
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun l _ ↦ measurableSet_ctmcJumpPrefix_eq i k l

/-- **The law of a function of the jump chain**: for a rate matrix `Q` on a finite state space
with the discrete σ-algebra and any map `F` from lists of states to a countable space with
measurable singletons, `F [Y 0, …, Y k]` has the law of `F` under `ctmcJumpPath hQ k i`. -/
theorem map_ctmcInputMeasure_comp_ctmcJumpPrefix (hQ : IsRateMatrix Q) (k : ℕ) (i : ι)
    {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β] [Countable β]
    (F : List ι → β) :
    (ctmcInputMeasure hQ).map (fun ω ↦ F (ctmcJumpPrefix i ω k)) =
      ((ctmcJumpPath hQ k i).map F).toMeasure := by
  classical
  have hfib : ∀ b, (fun ω ↦ F (ctmcJumpPrefix i ω k)) ⁻¹' {b} =
      ⋃ l : List ι, {ω | ctmcJumpPrefix i ω k = l} ∩ {_ω | F l = b} := by
    intro b
    ext ω
    simp
  have hm : ∀ b (l : List ι), MeasurableSet ({ω | ctmcJumpPrefix i ω k = l} ∩
      {_ω : ℕ → (ι → ι) × ℝ | F l = b}) := fun b l ↦ by
    by_cases h : F l = b
    · simpa [h] using measurableSet_ctmcJumpPrefix_eq i k l
    · simp [h]
  have hdisj : ∀ b, Pairwise (Function.onFun Disjoint fun l : List ι ↦
      {ω | ctmcJumpPrefix i ω k = l} ∩ {_ω : ℕ → (ι → ι) × ℝ | F l = b}) := by
    intro b l l' hll'
    refine Set.disjoint_left.2 fun ω h h' ↦ hll' ?_
    exact h.1.symm.trans h'.1
  refine Measure.ext_iff_singleton.2 fun b ↦ ?_
  rw [Measure.map_apply (measurable_comp_ctmcJumpPrefix i k F) (measurableSet_singleton b), hfib,
    measure_iUnion (hdisj b) (hm b), PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b),
    PMF.map_apply]
  refine tsum_congr fun l ↦ ?_
  by_cases h : F l = b
  · simp [h, ctmcInputMeasure_ctmcJumpPrefix_eq]
  · simp [h, Ne.symm h]

end ProbabilityTheory
