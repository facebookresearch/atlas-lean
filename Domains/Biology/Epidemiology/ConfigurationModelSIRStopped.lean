/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.ConfigurationModelSIRAnnealed
public import MathlibExt.Probability.ProbabilityMassFunction.KernelMartingale

/-!
# The annealed SIR chain stopped at a fixed number of firings

The annealed chain of `ConfigurationModelSIRAnnealed` is stopped as soon as no free half-edge
sits at an infective vertex (after which no vertex is ever infected again) or the number of free
half-edges has dropped to a threshold `Fmin`. The probability that the annealed chain ends with
fewer than `c` susceptibles is at most the probability that the stopped chain ends with fewer
than `c` susceptibles or with a free half-edge at an infective vertex
(`annFinal_le_stopFinal`).
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted

open Finset MathlibExt.Combinatorics.PerfectMatching MathlibExt.Probability.AbsorptionLaw
open MathlibExt.Probability.Process.EventJumpHold ProbabilityTheory
open scoped ENNReal

variable {n : ℕ} {d : Fin n → ℕ} {β ρ : ℝ}

/-- **Free half-edges at infective vertices.** For an annealed state `(x, F)`, the number of
half-edges in `F` whose vertex is infective.

Source: the number `X_{I,t}` of free infective half-edges at time `t` of the epidemic with the edges
revealed as it spreads in [S. Janson, M. Luczak and P. Windridge, *Law of large numbers for the SIR
epidemic on a random graph with given degrees* (Section 2, p. 6)][janson2014sir]. -/
def freeInf (s : AnnState d) : ℕ := (s.2.filter fun h => s.1 h.1 = 1).card

/-- **The stopping rule.** For `Fmin ∈ ℕ`, an annealed state `(x, F)` is stopped when `|F| ≤ Fmin`
or no half-edge in `F` lies at an infective vertex (`freeInf (x, F) = 0`).

Source: the second clause is the stopping rule of [S. Janson, M. Luczak and P. Windridge, *Law of
large numbers for the SIR epidemic on a random graph with given degrees* (Section 2,
p. 5)][janson2014sir], which stops the epidemic when no free infective half-edge is left; the first,
`|F| ≤ Fmin`, is introduced here, for the proof of the small-outbreak theorem. -/
def IsStopped (Fmin : ℕ) (s : AnnState d) : Prop := s.2.card ≤ Fmin ∨ freeInf s = 0

instance instDecidableIsStopped (Fmin : ℕ) (s : AnnState d) : Decidable (IsStopped Fmin s) := by
  unfold IsStopped; infer_instance

/-- **The stopped annealed chain.** For `β, ρ ≥ 0` and `Fmin ∈ ℕ`, the transition law from an
annealed state `s`: the point mass at `s` if `s` is stopped (`IsStopped Fmin s`), and the transition
law of the annealed chain (`annKernel`) otherwise.

Source: introduced here, for the proof of the small-outbreak theorem. -/
noncomputable def stopKernel (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) (Fmin : ℕ) (s : AnnState d) :
    PMF (AnnState d) :=
  if IsStopped Fmin s then PMF.pure s else annKernel hβ hρ s

theorem stopKernel_isGraded (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) (Fmin : ℕ) :
    IsGraded (stopKernel (d := d) hβ hρ Fmin) annGrade := by
  intro s
  by_cases hs : IsStopped Fmin s
  · exact Or.inl (by simp [stopKernel, hs])
  · rcases annKernel_isGraded hβ hρ s with h | h
    · exact Or.inl (by simp [stopKernel, hs, h])
    · exact Or.inr fun s' hs' => h s' (by simpa [stopKernel, hs] using hs')

/-- **Final state of the stopped chain.** For `β, ρ ≥ 0`, `Fmin ∈ ℕ` and an annealed state `s`,
the law of the state of the stopped chain (`stopKernel`) after `annGrade s` steps from `s`
(`absorbLaw`).

Source: introduced here, for the proof of the small-outbreak theorem. -/
noncomputable def stopFinal (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) (Fmin : ℕ) (s : AnnState d) :
    PMF (AnnState d) :=
  absorbLaw (stopKernel hβ hρ Fmin) annGrade s

/-! ### Without free infective half-edges nothing more is infected -/

private theorem freeInf_eq_zero_iff {s : AnnState d} : freeInf s = 0 ↔ ∀ h ∈ s.2, s.1 h.1 ≠ 1 := by
  simp [freeInf, filter_eq_empty_iff]

/-- From a state without free infective half-edges, every step keeps that property and the
number of susceptibles. -/
private theorem annKernel_support_of_freeInf_eq_zero {hβ : 0 ≤ β} {hρ : 0 ≤ ρ} {s : AnnState d}
    (hs : freeInf s = 0) {s' : AnnState d} (hs' : s' ∈ (annKernel hβ hρ s).support) :
    freeInf s' = 0 ∧ count 0 s'.1 = count 0 s.1 := by
  by_cases hW : totalRate (annRate β ρ) s = 0
  · rw [annKernel, jumpPMF_eq_pure_of_totalRate_eq_zero _ _ _ _ hW] at hs'
    rw [(PMF.mem_support_pure_iff _ _).mp hs']; exact ⟨hs, rfl⟩
  · obtain ⟨e, he, rfl⟩ := mem_support_jumpPMF hW hs'
    rw [freeInf_eq_zero_iff] at hs
    rcases e with ⟨h, h'⟩ | j
    · have hp : h ∈ s.2 ∧ s.1 h.1 = 1 ∧ h' ∈ s.2.erase h := by
        simp only [annRate] at he
        split_ifs at he with hc
        · exact hc
        · exact absurd rfl he
      exact absurd hp.2.1 (hs h hp.1)
    · have hj : s.1 j = 1 := by
        by_contra hc; exact he (by simp [annRate, hc])
      refine ⟨freeInf_eq_zero_iff.mpr fun g hg => ?_, ?_⟩
      · simp only [annSucc] at hg ⊢
        by_cases hgj : g.1 = j
        · rw [hgj, Function.update_self]; decide
        · rw [Function.update_of_ne hgj]; exact hs g hg
      · have h0 := count_update_add s.1 j 2 0
        simp only [annSucc, hj] at h0 ⊢
        simpa using h0

/-- A property closed under the steps of a graded kernel holds for its absorption law. -/
private theorem absorbLaw_support_subset {S : Type*} {K : S → PMF S} {P : S → Prop}
    (hP : ∀ s, P s → ∀ s' ∈ (K s).support, P s') :
    ∀ k s, P s → ∀ s' ∈ (iterLaw K k s).support, P s' := by
  intro k
  induction k with
  | zero =>
    intro s hs s' hs'
    change s' ∈ (PMF.pure s).support at hs'
    rw [(PMF.mem_support_pure_iff _ _).mp hs']; exact hs
  | succ k ih =>
    intro s hs s' hs'
    change s' ∈ ((K s).bind (iterLaw K k)).support at hs'
    rw [PMF.mem_support_bind_iff] at hs'
    obtain ⟨s₁, h₁, h₂⟩ := hs'
    exact ih s₁ (hP s hs s₁ h₁) s' h₂

/-! ### Comparison with the stopped chain -/

private theorem toOuterMeasure_le_one {α : Type*} (p : PMF α)
    (s : Set α) : p.toOuterMeasure s ≤ 1 :=
  le_trans (p.toOuterMeasure_mono (t := Set.univ) (Set.subset_univ _))
    (le_of_eq ((p.toOuterMeasure_apply_eq_one_iff _).mpr (Set.subset_univ _)))

/-- **Comparison with the stopped chain.** Let `β, ρ ≥ 0`, `Fmin ∈ ℕ`, `c ∈ ℝ` and let `s` be an
annealed state. The probability that the final vertex states of the annealed chain from `s`
(`annFinal`) have fewer than `c` susceptible vertices is at most the probability that the final
state of the stopped chain from `s` (`stopFinal`) has fewer than `c` susceptible vertices or a
free half-edge at an infective vertex.

Source: derived here. -/
theorem annFinal_le_stopFinal (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) (Fmin : ℕ) (c : ℝ) (s : AnnState d) :
    (annFinal hβ hρ s).toOuterMeasure {y | (count 0 y : ℝ) < c} ≤
      (stopFinal hβ hρ Fmin s).toOuterMeasure
        {s' | (count 0 s'.1 : ℝ) < c ∨ freeInf s' ≠ 0} := by
  induction hN : annGrade s using Nat.strong_induction_on generalizing s with
  | _ N ih =>
  by_cases hs : IsStopped Fmin s
  · have hstop : stopFinal hβ hρ Fmin s = PMF.pure s :=
      absorbLaw_of_pure (by simp [stopKernel, hs])
    rw [hstop, PMF.toOuterMeasure_pure_apply]
    split_ifs with hc
    · exact toOuterMeasure_le_one _ _
    · simp only [Set.mem_ofPred_eq] at hc
      push Not at hc
      obtain ⟨hc1, hc2⟩ := hc
      refine le_of_eq ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr ?_)
      rw [Set.disjoint_left]
      intro y hy hyc
      rw [annFinal, PMF.mem_support_map_iff] at hy
      obtain ⟨s', hs', rfl⟩ := hy
      have := absorbLaw_support_subset (K := annKernel hβ hρ)
        (P := fun s' => freeInf s' = 0 ∧ count 0 s'.1 = count 0 s.1)
        (fun s₁ h₁ s₂ h₂ => by
          obtain ⟨h₃, h₄⟩ := annKernel_support_of_freeInf_eq_zero h₁.1 h₂
          exact ⟨h₃, h₄.trans h₁.2⟩) _ s ⟨hc2, rfl⟩ s' hs'
      simp only [Set.mem_ofPred_eq] at hyc
      rw [this.2] at hyc
      linarith
  · by_cases hW : totalRate (annRate β ρ) s = 0
    · have hpure : annKernel hβ hρ s = PMF.pure s :=
        jumpPMF_eq_pure_of_totalRate_eq_zero _ _ _ _ hW
      have h1 : annFinal hβ hρ s = PMF.pure s.1 := by
        rw [annFinal, absorbLaw_of_pure hpure, PMF.pure_map]
      have h2 : stopFinal hβ hρ Fmin s = PMF.pure s :=
        absorbLaw_of_pure (by simp [stopKernel, hs, hpure])
      rw [h1, h2, PMF.toOuterMeasure_pure_apply, PMF.toOuterMeasure_pure_apply]
      split_ifs with ha hb <;> simp_all
    · have hlt : ∀ s' ∈ (annKernel hβ hρ s).support, annGrade s' < annGrade s := by
        intro s' hs'
        obtain ⟨e, he, rfl⟩ := mem_support_jumpPMF hW hs'
        exact annGrade_annSucc_lt he
      have hK : stopKernel hβ hρ Fmin s = annKernel hβ hρ s := by simp [stopKernel, hs]
      have h1 : annFinal hβ hρ s = (annKernel hβ hρ s).bind (annFinal hβ hρ) := by
        rw [annFinal, absorbLaw_of_lt (annKernel_isGraded hβ hρ) hlt, PMF.map_bind]
        rfl
      have h2 : stopFinal hβ hρ Fmin s =
          (annKernel hβ hρ s).bind (stopFinal hβ hρ Fmin) := by
        rw [stopFinal, absorbLaw_of_lt (stopKernel_isGraded hβ hρ Fmin) (by rw [hK]; exact hlt),
          hK]
        rfl
      rw [h1, h2, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
      refine tsum_le_tsum fun s' => ?_
      by_cases hs' : s' ∈ (annKernel hβ hρ s).support
      · exact mul_le_mul' le_rfl (ih _ (hN ▸ hlt s' hs') s' rfl)
      · rw [PMF.mem_support_iff, not_not] at hs'
        simp [hs']

end WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted
