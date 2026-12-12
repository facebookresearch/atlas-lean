/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Online.MatroidSecretary

/-!
# Matroid secretary problem: optimum and payoff

For a matroid secretary instance `P` on a finite type and a causal strategy `A`, the offline
optimum `P.opt` is the greatest total weight over independent sets and is attained; the
expected accepted weight `P.expectedWeight A` is the sum over arrival orders of the arrival
mass times the accepted weight; and if `A` is feasible for `P.matroid` then the expected
accepted weight is at most `P.opt`.

## Main results

* `Cslib.Algorithms.Lean.Online.MatroidSecretaryWanted.opt_expectedWeight`: the offline optimum
  is attained, the expected accepted weight is the average over arrival orders, and a feasible
  strategy's expected accepted weight is at most the optimum.

## References

* Moshe Babaioff, Nicole Immorlica and Robert Kleinberg, *Matroids, Secretary Problems, and
  Online Mechanisms*, Proceedings of the 18th ACM-SIAM Symposium on Discrete Algorithms (SODA),
  2007, pp. 434–443, §2.
-/

@[expose] public section

open scoped BigOperators NNReal ENNReal

namespace Cslib.Algorithms.Lean.Online.MatroidSecretaryWanted

open Cslib.Algorithms.Lean.Online.MatroidSecretary
open CompetitiveFramework (Strategy)

/-- **Matroid secretary problem: optimum and payoff.** For a matroid secretary instance `P` on a
finite type and a causal strategy `A`:
* the offline optimum `P.opt` is the largest total weight `∑_{e ∈ I} w(e)` of an independent set
  `I`, and is attained;
* the expected accepted weight is `∑_σ Pr[σ] · w(accepted A (arrivals σ))` over the uniform
  arrival law;
* if `A` is feasible for `P.matroid`, its expected accepted weight is at most `P.opt`.
Unlike the model in §2 of the source, this statement permits an empty ground type.
No competitive-ratio guarantee is asserted.

Source: Moshe Babaioff, Nicole Immorlica and Robert Kleinberg, *Matroids, Secretary Problems,
and Online Mechanisms*, Proceedings of the 18th ACM-SIAM Symposium on Discrete Algorithms
(SODA), 2007, pp. 434–443, §2. -/
public theorem opt_expectedWeight {E : Type*} [Fintype E] [DecidableEq E] (P : Instance E)
    (A : Strategy (E × ℝ≥0) Bool) :
    IsGreatest
      {z | ∃ I : Finset E, P.matroid.Indep (I : Set E) ∧ z = ∑ e ∈ I, P.weight e} P.opt ∧
    P.expectedWeight A =
      ∑ σ : ArrivalOrder E, (arrivalLaw E σ).toReal *
        ∑ e ∈ accepted A (P.arrivals σ), (P.weight e : ℝ) ∧
    (Feasible P.matroid A → P.expectedWeight A ≤ (P.opt : ℝ)) := by
  classical
  set s : Finset (Finset E) :=
    Finset.univ.filter (fun I : Finset E ↦ P.matroid.Indep (I : Set E)) with hs
  have hmem_of_indep : ∀ I : Finset E, P.matroid.Indep (I : Set E) → I ∈ s := by
    intro I hI
    rw [hs]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ I, hI⟩
  have hmem_empty : (∅ : Finset E) ∈ s := by
    have hindep : P.matroid.Indep ((∅ : Finset E) : Set E) := by
      rw [Finset.coe_empty]
      exact P.matroid.empty_indep
    exact hmem_of_indep ∅ hindep
  have hne : s.Nonempty := ⟨∅, hmem_empty⟩
  have hopt : P.opt = s.sup (fun I ↦ ∑ e ∈ I, P.weight e) := rfl
  obtain ⟨I0, hI0mem, hI0eq⟩ :=
    Finset.exists_mem_eq_sup s hne (fun I ↦ ∑ e ∈ I, P.weight e)
  have hI0indep : P.matroid.Indep (I0 : Set E) := (Finset.mem_filter.mp hI0mem).2
  have h1mem : P.opt ∈ {z | ∃ I : Finset E,
      P.matroid.Indep (I : Set E) ∧ z = ∑ e ∈ I, P.weight e} := by
    refine ⟨I0, hI0indep, ?_⟩
    rw [hopt, hI0eq]
  have h1ub : P.opt ∈ upperBounds {z | ∃ I : Finset E,
      P.matroid.Indep (I : Set E) ∧ z = ∑ e ∈ I, P.weight e} := by
    intro z hz
    obtain ⟨I, hIindep, rfl⟩ := hz
    rw [hopt]
    exact Finset.le_sup (f := fun I ↦ ∑ e ∈ I, P.weight e)
      (hmem_of_indep I hIindep)
  have h1 : IsGreatest {z | ∃ I : Finset E,
      P.matroid.Indep (I : Set E) ∧ z = ∑ e ∈ I, P.weight e} P.opt :=
    ⟨h1mem, h1ub⟩
  let : MeasurableSpace (ArrivalOrder E) := ⊤
  let : MeasurableSingletonClass (ArrivalOrder E) := ⟨fun _ ↦ trivial⟩
  have hP : P.expectedWeight A = (arrivalLaw E).expect
      (fun σ ↦ ∑ e ∈ accepted A (P.arrivals σ), (P.weight e : ℝ)) := rfl
  have h2 : P.expectedWeight A = ∑ σ : ArrivalOrder E, (arrivalLaw E σ).toReal *
      ∑ e ∈ accepted A (P.arrivals σ), (P.weight e : ℝ) := by
    rw [hP, PMF.expect_eq_sum]
  have h3 : Feasible P.matroid A → P.expectedWeight A ≤ (P.opt : ℝ) := by
    intro hA
    obtain ⟨-, hindep⟩ := hA
    have hindep_full : ∀ σ : ArrivalOrder E,
        P.matroid.Indep (accepted A (P.arrivals σ) : Set E) := by
      intro σ
      have h := hindep P rfl σ (P.arrivals σ).length
      rwa [List.take_length] at h
    have hle_nn : ∀ σ : ArrivalOrder E,
        (∑ e ∈ accepted A (P.arrivals σ), P.weight e) ≤ P.opt := by
      intro σ
      rw [hopt]
      exact Finset.le_sup (f := fun I ↦ ∑ e ∈ I, P.weight e)
        (hmem_of_indep _ (hindep_full σ))
    have hle : ∀ σ : ArrivalOrder E,
        (∑ e ∈ accepted A (P.arrivals σ), (P.weight e : ℝ)) ≤ (P.opt : ℝ) := by
      intro σ
      rw [← NNReal.coe_sum]
      exact NNReal.coe_le_coe.mpr (hle_nn σ)
    have hsum : ∑ σ : ArrivalOrder E, (arrivalLaw E σ).toReal = 1 := by
      have h1mass : ∑ σ : ArrivalOrder E, arrivalLaw E σ = 1 :=
        (tsum_fintype _).symm.trans (PMF.tsum_coe _)
      have h2mass : (∑ σ : ArrivalOrder E, arrivalLaw E σ).toReal = (1 : ℝ≥0∞).toReal :=
        congrArg ENNReal.toReal h1mass
      rw [ENNReal.toReal_sum (fun σ _ ↦ PMF.apply_ne_top _ σ),
        ENNReal.toReal_one] at h2mass
      exact h2mass
    rw [h2]
    calc ∑ σ : ArrivalOrder E, (arrivalLaw E σ).toReal *
            ∑ e ∈ accepted A (P.arrivals σ), (P.weight e : ℝ)
        ≤ ∑ σ : ArrivalOrder E, (arrivalLaw E σ).toReal * (P.opt : ℝ) :=
          Finset.sum_le_sum fun σ _ ↦
            mul_le_mul_of_nonneg_left (hle σ) ENNReal.toReal_nonneg
      _ = (∑ σ : ArrivalOrder E, (arrivalLaw E σ).toReal) * (P.opt : ℝ) :=
          (Finset.sum_mul _ _ _).symm
      _ = (P.opt : ℝ) := by rw [hsum, one_mul]
  exact ⟨h1, h2, h3⟩

end Cslib.Algorithms.Lean.Online.MatroidSecretaryWanted

end
