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
for every signal `π̂`.

## References

* B. Brooks, A. Frankel and E. Kamenica, *Comparisons of signals*,
  American Economic Review 114(9) (2024), 2981–3006,
  https://doi.org/10.1257/aer.20230430: Section I (signals, realizations,
  the join) and Section IV (strengthening).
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

end Domains.Economics.SignalStrengthening
