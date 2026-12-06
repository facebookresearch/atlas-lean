/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Graph.BipartiteMatching
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Matroid secretary problem

A specification of the online experiment, its offline comparator, and the matroid refinements.
-/

@[expose] public section

open scoped BigOperators NNReal ENNReal

universe u v

namespace Cslib.Algorithms.Lean.Online.MatroidSecretaryWanted

/-- A finite matroid with nonnegative weights on its entire ground type. -/
structure Instance (E : Type u) [Fintype E] where
  matroid : Matroid E
  ground_eq : matroid.E = Set.univ
  weight : E → ℝ≥0

/-- Each ground element appears exactly once. -/
abbrev ArrivalOrder (E : Type u) [Fintype E] := Fin (Fintype.card E) ≃ E

/-- A decision uses only the observations through the current arrival. -/
abbrev Strategy (E : Type u) := List (E × ℝ≥0) → Bool

def arrivals {E : Type u} [Fintype E] (w : E → ℝ≥0) (σ : ArrivalOrder E) :
    List (E × ℝ≥0) :=
  List.ofFn fun i ↦ (σ i, w (σ i))

def run {E : Type u} (A : Strategy E) (xs : List (E × ℝ≥0)) :
    List ((E × ℝ≥0) × Bool) :=
  xs.zipIdx.map fun (x, i) ↦ (x, A (xs.take (i + 1)))

noncomputable def accepted {E : Type u} (A : Strategy E) (xs : List (E × ℝ≥0)) :
    Finset E := by
  classical
  exact ((run A xs).filterMap fun (x, d) ↦ if d then some x.1 else none).toFinset

def totalWeight {E : Type u} (w : E → ℝ≥0) (I : Finset E) : ℝ≥0 := ∑ e ∈ I, w e

open Classical in
/-- Data and specifications for the secretary experiment and its matroid refinements. -/
structure Model (E : Type u) [Fintype E] where
  arrivalLaw : PMF (ArrivalOrder E)
  uniform : ∀ σ, arrivalLaw σ = (Nat.factorial (Fintype.card E) : ℝ≥0∞)⁻¹
  run_prefix : ∀ (A : Strategy E) (xs : List (E × ℝ≥0)) (k : ℕ),
    run A (xs.take k) = (run A xs).take k
  feasible : Matroid E → Strategy E → Prop
  feasible_iff : ∀ M A, feasible M A ↔
    M.E = Set.univ ∧ ∀ (w : E → ℝ≥0) (σ : ArrivalOrder E) (k : ℕ),
      M.Indep (accepted A ((arrivals w σ).take k) : Set E)
  opt : Instance E → ℝ≥0
  opt_spec : ∀ P, IsGreatest
    {z | ∃ I : Finset E, P.matroid.Indep (I : Set E) ∧ z = totalWeight P.weight I}
    (opt P)
  expectedWeight : Instance E → Strategy E → ℝ
  expectedWeight_eq : ∀ P A, expectedWeight P A =
    ∑ σ : ArrivalOrder E, (arrivalLaw σ).toReal *
      (totalWeight P.weight (accepted A (arrivals P.weight σ)) : ℝ)
  expectedWeight_le_opt : ∀ P A, feasible P.matroid A → expectedWeight P A ≤ (opt P : ℝ)
  wellBehaved : (E → ℝ≥0) → Prop
  wellBehaved_iff : ∀ w, wellBehaved w ↔
    ∀ (e f : E), e ≠ f → w e = w f → w e = 0
  rankOne : Matroid E → Prop
  rankOne_iff : ∀ M, rankOne M ↔ Nonempty E ∧ M.E = Set.univ ∧
    ∀ I : Finset E, M.Indep (I : Set E) ↔ I.card ≤ 1
  partition : {B : Type v} → (E → B) → Matroid E → Prop
  partition_iff : ∀ {B : Type v} (block : E → B) M,
    partition block M ↔ M.E = Set.univ ∧
      ∀ I : Set E, M.Indep I ↔ Set.InjOn block I
  transversal : ∀ {a b : ℕ}, (Fin a ≃ E) → (Fin a → List (Fin b)) → Matroid E → Prop
  transversal_iff : ∀ {a b : ℕ} (label : Fin a ≃ E) (adj : Fin a → List (Fin b)) M,
    transversal label adj M ↔ M.E = Set.univ ∧ ∀ I : Finset E,
      M.Indep (I : Set E) ↔ ∃ m : Finset (Fin a × Fin b),
        Cslib.Algorithms.Lean.BipartiteMatching.IsMatching adj m ∧
          m.image (fun p ↦ label p.1) = I

/-- **Matroid secretary problem.** Construct the model on any finite ground type: a uniformly
random order reveals each element and its nonnegative weight; an online strategy makes
irrevocable Boolean decisions from observed prefixes and is feasible exactly when every
accepted prefix is independent for every weight assignment and order. Its expected accepted
weight is compared with an attained maximum over all independent sets and cannot exceed it
when the strategy is feasible. Well-behavedness is a separate predicate allowing equal weights
on distinct elements only at zero. The classical
case has a nonempty ground set and exactly the sets of size at most one independent; the
unit-capacity partition case allows at most one element per block; the transversal
case has exactly the left sets covered by a matching. A labeling identifies any finite left
side with the prerequisite's numbered vertices. Empty ground sets are allowed, giving zero
optimum and payoff. No competitive-ratio guarantee is asserted.

Source: Moshe Babaioff, Nicole Immorlica and Robert Kleinberg, *Matroids, Secretary Problems,
and Online Mechanisms*, Proceedings of the 18th ACM-SIAM Symposium on Discrete Algorithms
(SODA), 2007, pp. 434–443, §2, §4 and §6. -/
def_wanted matroidSecretaryModel (E : Type u) [Fintype E] : Model.{u, v} E

end Cslib.Algorithms.Lean.Online.MatroidSecretaryWanted

end
