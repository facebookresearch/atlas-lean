/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.YuleImmigration

/-!
# Families observable from the start of immigration

An immigrant's arrival counts as a birth. Thus in the first observation window all immigrants
arriving before its right endpoint are observed. The endpoint itself has zero probability of
being an arrival, since each arrival time has a gamma density.
-/

open Finset MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Domains.Biology.PopulationGenetics.YuleImmigration

/-- In the window `(0,b)` of a Yule process with immigration of positive rate `θ`, the family
count is Poisson with mean `θ b`. This includes `b = 0`, when the window is empty.

Sources: da Silva, Jamshidpey and Tavaré, *Another view of sequential sampling in the birth
process with immigration*, arXiv:2210.07307v2, §3, Corollary 1 (case `a = 0`); the zero-length
case follows from the count definition. -/
public theorem IsYuleImmigration.hasLaw_observableCount_zero_left {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {θ : ℝ≥0} {T : ℕ → Ω → ℝ} {E : ℕ → ℕ → Ω → ℝ}
    (h : IsYuleImmigration θ T E P) (hθ : 0 < θ) (b : ℝ≥0) :
    HasLaw (observableCount T E 0 b) (poissonMeasure (θ * b)) P := by
  have hhold : ∀ᵐ ω ∂P, ∀ k j, 0 < E k j ω := by
    refine ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun j ↦ ?_
    have hp := PoissonProcess.ae_interarrival_pos (r := (j : ℝ≥0) + 1) (by positivity)
      (T := fun _ : ℕ ↦ E k j) (P := P) (fun _ ↦ by simpa using h.hasLaw_holding k j)
    filter_upwards [hp] with ω hω using hω 0
  have hboundary : ∀ᵐ ω ∂P, ∀ k, PoissonProcess.arrivalTime T (k + 1) ω ≠ b := by
    refine ae_all_iff.mpr fun k ↦ ?_
    have hl := PoissonProcess.hasLaw_arrivalTime hθ h.hasLaw_interarrival h.iIndepFun_interarrival k
    refine (hl.ae_iff (p := fun x ↦ x ≠ (b : ℝ)) (by measurability)).2 ?_
    simp [ae_iff, gammaMeasure]
  apply (PoissonProcess.hasLaw_count hθ h.hasLaw_interarrival h.iIndepFun_interarrival b).congr
  filter_upwards [PoissonProcess.ae_interarrival_pos hθ h.hasLaw_interarrival, hhold, hboundary]
    with ω hT hE hb
  unfold observableCount PoissonProcess.count
  congr 1
  ext k
  change IsObservable T E k 0 b ω ↔ _
  constructor
  · rintro ⟨j, _, hj⟩
    have hn : 0 ≤ ∑ i ∈ range j, E k i ω := sum_nonneg fun i _ ↦ (hE k i).le
    change PoissonProcess.arrivalTime T (k + 1) ω + _ < (b : ℝ) at hj
    change PoissonProcess.arrivalTime T (k + 1) ω ≤ b
    linarith
  · intro hk
    apply isObservable_of_mem
    refine ⟨?_, lt_of_le_of_ne hk (hb k)⟩
    simpa only [PoissonProcess.arrivalTime_zero] using
      (PoissonProcess.arrivalTime_strictMono hT (Nat.zero_lt_succ k))

end Domains.Biology.PopulationGenetics.YuleImmigration
