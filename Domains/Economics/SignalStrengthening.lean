/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.Compact

/-!
# Signals as partitions and their strengthening

A signal on a nonempty finite state space `Ω` is a finite partition of
`Ω × [0, 1]` into nonempty realizations, in the per-state-section sense: each
section `{x | (ω, x) ∈ s}` is null-measurable for Lebesgue measure. The join
`π ∨ π'` of two signals is the signal whose realizations are the nonempty
intersections of a realization of `π` with a realization of `π'`; the trivial
signal `π̲` has the single realization `Ω × [0, 1]`. The strengthening `P̄` of a
relation `P` on signals holds of `(π, π')` when `P` holds of `(π ∨ π̂, π' ∨ π̂)`
for every signal `π̂`. For the strengthened comparisons, the module also defines
the posterior after a realization and the experiment of a signal, Blackwell
equivalence, sufficiency, martingale dominance over interior priors, the belief
coarsening that pools realizations with equal posteriors, and Lehmann's class of
monotone decision problems for a linear order on `Ω`.

## References

* B. Brooks, A. Frankel and E. Kamenica, *Comparisons of signals*,
  American Economic Review 114(9) (2024), 2981–3006,
  https://doi.org/10.1257/aer.20230430: Section I (signals, realizations,
  the join) and Section IV (strengthening).
* [B. Brooks, A. Frankel and E. Kamenica, *Comparisons of signals* (§2, p. 6;
  §4.1–4.3, pp. 11–16; Appendix A.2, pp. 27–28)][brooks2024comparisonsauthors]: the
  authors' version of March 2024, which numbers its sections differently from the
  journal version above. The definitions for the strengthened comparisons follow it.
-/

@[expose] public section

open scoped Set

namespace Domains.Economics.SignalStrengthening

/-- **Signal on a finite state space.** A finite partition of `Ω × [0, 1]` into nonempty
realizations, each of whose state sections `{x | (ω, x) ∈ s}` is null-measurable for Lebesgue
measure. -/
structure Signal (Ω : Type*) [Fintype Ω] [Nonempty Ω] where
  /-- The finite set of realizations of the signal. -/
  realizations : Finset (Set (Ω × ℝ))
  /-- There is at least one realization. -/
  nonempty : realizations.Nonempty
  /-- Every realization lies in `Ω × [0, 1]`. -/
  mem_subset : ∀ s ∈ realizations, s ⊆ Set.univ ×ˢ Set.Icc (0 : ℝ) 1
  /-- Every realization is nonempty. -/
  mem_nonempty : ∀ s ∈ realizations, s.Nonempty
  /-- Every realization has Lebesgue-measurable state sections. -/
  mem_measurable : ∀ s ∈ realizations, ∀ ω : Ω,
    MeasureTheory.NullMeasurableSet {x : ℝ | (ω, x) ∈ s} MeasureTheory.volume
  /-- Distinct realizations are disjoint. -/
  pairwise_disjoint :
    ∀ s ∈ realizations, ∀ t ∈ realizations, s ≠ t → Disjoint s t
  /-- The realizations cover `Ω × [0, 1]`. -/
  covers : ⋃ s ∈ realizations, s = Set.univ ×ˢ Set.Icc (0 : ℝ) 1

/-- **Realizations of the join of two signals.** The nonempty intersections of a realization
of `π` with a realization of `π'`. -/
noncomputable def joinRealizations (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    (π π' : Signal Ω) : Finset (Set (Ω × ℝ)) := by
  classical
  exact ((π.realizations.product π'.realizations).image
    (fun st => st.1 ∩ st.2)).filter Set.Nonempty

/-- A nonempty intersection of realizations lies in the join. -/
private theorem mem_joinRealizations (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    (π π' : Signal Ω) {s t : Set (Ω × ℝ)}
    (hs : s ∈ π.realizations) (ht : t ∈ π'.realizations)
    (hne : (s ∩ t).Nonempty) : s ∩ t ∈ joinRealizations Ω π π' := by
  simp only [joinRealizations, Finset.mem_filter, Finset.mem_image]
  exact ⟨⟨(s, t), Finset.mem_product.mpr ⟨hs, ht⟩, rfl⟩, hne⟩

/-- Every realization of the join is a nonempty intersection of realizations. -/
private theorem exists_of_mem_joinRealizations (Ω : Type*) [Fintype Ω]
    [Nonempty Ω] (π π' : Signal Ω) {u : Set (Ω × ℝ)}
    (h : u ∈ joinRealizations Ω π π') :
    ∃ s ∈ π.realizations, ∃ t ∈ π'.realizations,
      (s ∩ t).Nonempty ∧ u = s ∩ t := by
  simp only [joinRealizations, Finset.mem_filter, Finset.mem_image] at h
  obtain ⟨⟨⟨s, t⟩, hst, hstu⟩, hne⟩ := h
  obtain ⟨hs, ht⟩ := Finset.mem_product.mp hst
  subst hstu
  exact ⟨s, hs, t, ht, hne, rfl⟩

/-- **Join of two signals.** The signal whose realizations are the nonempty intersections of
a realization of `π` with a realization of `π'`. -/
noncomputable def Signal.join (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    (π π' : Signal Ω) : Signal Ω where
  realizations := joinRealizations Ω π π'
  nonempty := by
    obtain ⟨ω⟩ := (inferInstance : Nonempty Ω)
    have hmem : (ω, (0 : ℝ)) ∈ ⋃ s ∈ π.realizations, s := by
      rw [π.covers]
      exact Set.mk_mem_prod (Set.mem_univ ω)
        (Set.mem_Icc.mpr ⟨le_rfl, zero_le_one⟩)
    have hmem' : (ω, (0 : ℝ)) ∈ ⋃ s ∈ π'.realizations, s := by
      rw [π'.covers]
      exact Set.mk_mem_prod (Set.mem_univ ω)
        (Set.mem_Icc.mpr ⟨le_rfl, zero_le_one⟩)
    simp only [Set.mem_iUnion] at hmem hmem'
    obtain ⟨s, hs, hxs⟩ := hmem
    obtain ⟨t, ht, hxt⟩ := hmem'
    exact ⟨s ∩ t, mem_joinRealizations Ω π π' hs ht
      ⟨_, Set.mem_inter hxs hxt⟩⟩
  mem_subset := by
    intro u hu
    obtain ⟨s, hs, t, ht, hne, rfl⟩ :=
      exists_of_mem_joinRealizations Ω π π' hu
    exact Set.inter_subset_left.trans (π.mem_subset s hs)
  mem_nonempty := by
    intro u hu
    obtain ⟨s, hs, t, ht, hne, rfl⟩ :=
      exists_of_mem_joinRealizations Ω π π' hu
    exact hne
  mem_measurable := by
    intro u hu ω
    obtain ⟨s, hs, t, ht, hne, rfl⟩ :=
      exists_of_mem_joinRealizations Ω π π' hu
    have h1 := π.mem_measurable s hs ω
    have h2 := π'.mem_measurable t ht ω
    have heq : {x : ℝ | (ω, x) ∈ s ∩ t} =
        {x : ℝ | (ω, x) ∈ s} ∩ {x : ℝ | (ω, x) ∈ t} := by
      ext x
      simp
    rw [heq]
    exact h1.inter h2
  pairwise_disjoint := by
    intro u₁ hu₁ u₂ hu₂ hne
    obtain ⟨s₁, hs₁, t₁, ht₁, hne₁, rfl⟩ :=
      exists_of_mem_joinRealizations Ω π π' hu₁
    obtain ⟨s₂, hs₂, t₂, ht₂, hne₂, rfl⟩ :=
      exists_of_mem_joinRealizations Ω π π' hu₂
    by_cases hs : s₁ = s₂
    · by_cases ht : t₁ = t₂
      · subst hs
        subst ht
        exact (hne rfl).elim
      · exact (π'.pairwise_disjoint t₁ ht₁ t₂ ht₂ ht).mono
          Set.inter_subset_right Set.inter_subset_right
    · exact (π.pairwise_disjoint s₁ hs₁ s₂ hs₂ hs).mono
        Set.inter_subset_left Set.inter_subset_left
  covers := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨u, hu, hxu⟩
      obtain ⟨s, hs, t, ht, hne, rfl⟩ :=
        exists_of_mem_joinRealizations Ω π π' hu
      rw [Set.mem_inter_iff] at hxu
      exact π.mem_subset s hs hxu.1
    · intro hx
      have hxπ : x ∈ ⋃ s ∈ π.realizations, s := by
        rw [π.covers]
        exact hx
      have hxπ' : x ∈ ⋃ s ∈ π'.realizations, s := by
        rw [π'.covers]
        exact hx
      simp only [Set.mem_iUnion] at hxπ hxπ'
      obtain ⟨s, hs, hxs⟩ := hxπ
      obtain ⟨t, ht, hxt⟩ := hxπ'
      exact ⟨s ∩ t, mem_joinRealizations Ω π π' hs ht
        ⟨x, Set.mem_inter hxs hxt⟩, Set.mem_inter hxs hxt⟩

/-- **Trivial signal.** The signal with the single realization `Ω × [0, 1]`. -/
noncomputable def Signal.trivial (Ω : Type*) [Fintype Ω] [Nonempty Ω] :
    Signal Ω where
  realizations := {Set.univ ×ˢ Set.Icc (0 : ℝ) 1}
  nonempty := Finset.singleton_nonempty _
  mem_subset := by
    intro s hs
    rw [Finset.mem_singleton] at hs
    rw [hs]
  mem_nonempty := by
    intro s hs
    rw [Finset.mem_singleton] at hs
    subst hs
    obtain ⟨ω⟩ := (inferInstance : Nonempty Ω)
    exact ⟨(ω, (0 : ℝ)), Set.mk_mem_prod (Set.mem_univ ω)
      (Set.mem_Icc.mpr ⟨le_rfl, zero_le_one⟩)⟩
  mem_measurable := by
    intro s hs ω
    rw [Finset.mem_singleton] at hs
    subst hs
    have heq : {x : ℝ | (ω, x) ∈ Set.univ ×ˢ Set.Icc (0 : ℝ) 1} =
        Set.Icc (0 : ℝ) 1 := by
      ext x
      simp
    rw [heq]
    exact measurableSet_Icc.nullMeasurableSet
  pairwise_disjoint := by
    intro s hs t ht hne
    rw [Finset.mem_singleton] at hs ht
    subst hs
    subst ht
    exact (hne rfl).elim
  covers := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_singleton]
    constructor
    · rintro ⟨u, rfl, hxu⟩
      exact hxu
    · intro hx
      exact ⟨_, rfl, hx⟩

/-- **Strengthening of a relation on signals.** `strengthening Ω P π π'` holds when
`P (π ∨ π̂) (π' ∨ π̂)` holds for every signal `π̂`. -/
def strengthening (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    (P : Signal Ω → Signal Ω → Prop) : Signal Ω → Signal Ω → Prop :=
  fun π π' => ∀ πh : Signal Ω, P (Signal.join Ω π πh) (Signal.join Ω π' πh)

abbrev DecisionProblem (Ω : Type*) :=
  {A : Set (Ω → ℝ) // A.Nonempty ∧ IsCompact A}

noncomputable def sectionProbability (Ω : Type*) (s : Set (Ω × ℝ)) (ω : Ω) : ℝ :=
  MeasureTheory.volume.real {x : ℝ | (ω, x) ∈ s}

noncomputable def eventProbability (Ω : Type*) [Fintype Ω]
    (μ : Ω → ℝ) (s : Set (Ω × ℝ)) : ℝ :=
  ∑ ω, μ ω * sectionProbability Ω s ω

noncomputable def signalValue (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    (μ : Ω → ℝ) (D : DecisionProblem Ω) (π : Signal Ω) : ℝ :=
  ∑ s ∈ π.realizations,
    sSup ((fun a : Ω → ℝ => ∑ ω, μ ω * sectionProbability Ω s ω * a ω) '' D.val)

def valueDominates (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    (μ : Ω → ℝ) (𝒟 : Set (DecisionProblem Ω)) (π π' : Signal Ω) : Prop :=
  ∀ D ∈ 𝒟, signalValue Ω μ D π' ≤ signalValue Ω μ D π

def blackwellDominates (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    (μ : Ω → ℝ) : Signal Ω → Signal Ω → Prop :=
  valueDominates Ω μ Set.univ

def IsDiscriminating (Ω : Type*) (𝒟 : Set (DecisionProblem Ω)) : Prop :=
  ∀ ω₁ ω₂ : Ω, ω₁ ≠ ω₂ → ∃ D ∈ 𝒟,
    ¬ ∃ a ∈ D.val, IsMaxOn (fun b => b ω₁) D.val a ∧
      IsMaxOn (fun b => b ω₂) D.val a

def revealOrRefine (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    (μ : Ω → ℝ) (π π' : Signal Ω) : Prop :=
  ∀ s ∈ π.realizations, 0 < eventProbability Ω μ s →
    Set.Subsingleton {ω : Ω | 0 < sectionProbability Ω s ω} ∨
      ∃ s' ∈ π'.realizations, eventProbability Ω μ (s \ s') = 0

-- The posterior belief after the realization `s` under the prior `μ`, by Bayes' rule. When `s`
-- has probability zero, every coordinate is `0`.
@[nolint docBlame]
noncomputable def posterior (Ω : Type*) [Fintype Ω] (μ : Ω → ℝ) (s : Set (Ω × ℝ)) : Ω → ℝ :=
  fun ω => μ ω * sectionProbability Ω s ω / eventProbability Ω μ s

-- The experiment induced by `π` under the prior `μ`: the distribution of the posterior, as the
-- weight that each belief receives, summed over the realizations of `π` that induce it.
@[nolint docBlame]
noncomputable def experiment (Ω : Type*) [Fintype Ω] [Nonempty Ω] (μ : Ω → ℝ)
    (π : Signal Ω) : (Ω → ℝ) →₀ ℝ :=
  ∑ s ∈ π.realizations, Finsupp.single (posterior Ω μ s) (eventProbability Ω μ s)

-- Two signals are Blackwell equivalent when they induce the same experiment.
@[nolint docBlame]
def blackwellEquivalent (Ω : Type*) [Fintype Ω] [Nonempty Ω] (μ : Ω → ℝ)
    (π π' : Signal Ω) : Prop :=
  experiment Ω μ π = experiment Ω μ π'

-- `π` is sufficient for `π'` when the join `π ∨ π'` has the value of `π` in every decision
-- problem.
@[nolint docBlame]
def sufficient (Ω : Type*) [Fintype Ω] [Nonempty Ω] (μ : Ω → ℝ) (π π' : Signal Ω) : Prop :=
  ∀ D : DecisionProblem Ω, signalValue Ω μ D (Signal.join Ω π π') = signalValue Ω μ D π

-- `π` martingale dominates `π'` when, for every interior prior, the expected posterior of `π`
-- conditional on each positive-probability realization `s'` of `π'` is the posterior after
-- `s'`; the conditional probability of `s` given `s'` is `Pr(s ∩ s') / Pr(s')`.
@[nolint docBlame]
def martingaleDominates (Ω : Type*) [Fintype Ω] [Nonempty Ω] (π π' : Signal Ω) : Prop :=
  ∀ μ : Ω → ℝ, (∀ ω, 0 < μ ω) → ∑ ω, μ ω = 1 →
    ∀ s' ∈ π'.realizations, 0 < eventProbability Ω μ s' →
      ∑ s ∈ π.realizations,
          (eventProbability Ω μ (s ∩ s') / eventProbability Ω μ s') • posterior Ω μ s =
        posterior Ω μ s'

-- The pool of `s`: the union of the realizations of `π` with the same posterior as `s`.
@[nolint docBlame]
noncomputable def beliefPool (Ω : Type*) [Fintype Ω] [Nonempty Ω] (μ : Ω → ℝ)
    (π : Signal Ω) (s : Set (Ω × ℝ)) : Set (Ω × ℝ) := by
  classical
  exact ⋃ t ∈ π.realizations.filter (fun t => posterior Ω μ t = posterior Ω μ s), t

private theorem mem_beliefPool (Ω : Type*) [Fintype Ω] [Nonempty Ω] (μ : Ω → ℝ)
    (π : Signal Ω) (s : Set (Ω × ℝ)) (x : Ω × ℝ) :
    x ∈ beliefPool Ω μ π s ↔
      ∃ t ∈ π.realizations, posterior Ω μ t = posterior Ω μ s ∧ x ∈ t := by
  classical
  simp only [beliefPool, Set.mem_iUnion, Finset.mem_filter, exists_prop, and_assoc]

-- The belief coarsening of `π` under the prior `μ`: it pools the realizations of `π` that
-- induce the same posterior. All realizations of probability zero form one pool.
@[nolint docBlame]
noncomputable def Signal.beliefCoarsening (Ω : Type*) [Fintype Ω] [Nonempty Ω] (μ : Ω → ℝ)
    (π : Signal Ω) : Signal Ω where
  realizations := by
    classical
    exact π.realizations.image (beliefPool Ω μ π)
  nonempty := by
    classical
    exact π.nonempty.image _
  mem_subset := by
    classical
    intro u hu x hx
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨t, ht, -, hxt⟩ := (mem_beliefPool Ω μ π s x).mp hx
    exact π.mem_subset t ht hxt
  mem_nonempty := by
    classical
    intro u hu
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨x, hx⟩ := π.mem_nonempty s hs
    exact ⟨x, (mem_beliefPool Ω μ π s x).mpr ⟨s, hs, rfl, hx⟩⟩
  mem_measurable := by
    classical
    intro u hu ω
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hu
    have heq : {x : ℝ | (ω, x) ∈ beliefPool Ω μ π s} =
        ⋃ t ∈ π.realizations.filter (fun t => posterior Ω μ t = posterior Ω μ s),
          {x : ℝ | (ω, x) ∈ t} := by
      ext x
      simp only [Set.mem_ofPred_eq, mem_beliefPool, Set.mem_iUnion, Finset.mem_filter,
        exists_prop, and_assoc]
    rw [heq]
    exact Finset.nullMeasurableSet_biUnion _ fun t ht =>
      π.mem_measurable t (Finset.mem_filter.mp ht).1 ω
  pairwise_disjoint := by
    classical
    intro u₁ hu₁ u₂ hu₂ hne
    obtain ⟨s₁, -, rfl⟩ := Finset.mem_image.mp hu₁
    obtain ⟨s₂, -, rfl⟩ := Finset.mem_image.mp hu₂
    have hpost : posterior Ω μ s₁ ≠ posterior Ω μ s₂ := by
      intro h
      apply hne
      ext x
      simp only [mem_beliefPool, h]
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨t₁, ht₁, hp₁, hxt₁⟩ := (mem_beliefPool Ω μ π s₁ x).mp hx₁
    obtain ⟨t₂, ht₂, hp₂, hxt₂⟩ := (mem_beliefPool Ω μ π s₂ x).mp hx₂
    have hne' : t₁ ≠ t₂ := by
      rintro rfl
      exact hpost (hp₁.symm.trans hp₂)
    exact Set.disjoint_left.mp (π.pairwise_disjoint t₁ ht₁ t₂ ht₂ hne') hxt₁ hxt₂
  covers := by
    classical
    ext x
    simp only [Set.mem_iUnion, Finset.mem_image, exists_prop]
    constructor
    · rintro ⟨u, ⟨s, -, rfl⟩, hx⟩
      obtain ⟨t, ht, -, hxt⟩ := (mem_beliefPool Ω μ π s x).mp hx
      exact π.mem_subset t ht hxt
    · intro hx
      have hx' : x ∈ ⋃ s ∈ π.realizations, s := by
        rw [π.covers]
        exact hx
      simp only [Set.mem_iUnion, exists_prop] at hx'
      obtain ⟨s, hs, hxs⟩ := hx'
      exact ⟨_, ⟨s, hs, rfl⟩, (mem_beliefPool Ω μ π s x).mpr ⟨s, hs, rfl, hxs⟩⟩

-- Lehmann's class of monotone decision problems for the order `le` on states. A problem is
-- monotone when, for some linear order on its actions (each action is its payoff vector), every
-- state has a unique optimal action, the optimal action is nondecreasing in the state, and
-- moving an action farther from the optimal action of a state, in either direction, never
-- raises its payoff in that state.
@[nolint docBlame]
def lehmannClass (Ω : Type*) (le : Ω → Ω → Prop) : Set (DecisionProblem Ω) :=
  {D | ∃ r : (Ω → ℝ) → (Ω → ℝ) → Prop, IsLinearOrder (Ω → ℝ) r ∧
    ∃ best : Ω → (Ω → ℝ),
      (∀ ω, best ω ∈ D.val ∧ ∀ a ∈ D.val, a ≠ best ω → a ω < best ω ω) ∧
      (∀ ω ω', le ω ω' → r (best ω) (best ω')) ∧
      (∀ ω, ∀ a ∈ D.val, ∀ a' ∈ D.val, r (best ω) a → r a a' → a' ω ≤ a ω) ∧
      (∀ ω, ∀ a ∈ D.val, ∀ a' ∈ D.val, r a (best ω) → r a' a → a' ω ≤ a ω)}

end Domains.Economics.SignalStrengthening
