/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.CTLStarSemantics
public import Cslib.Foundations.Semantics.LTS.Bisimulation

/-!
# Bisimulation preserves CTL* and simulation preserves ACTL*

Two total Kripke structures over the same atoms are represented by unit-labelled transition
systems with valuations. A relation that agrees on every atom at related states preserves
CTL* satisfaction in both directions if it is a bisimulation. If it is only a forward
simulation, ACTL* satisfaction goes from the simulating state to the simulated state.
There is no finiteness requirement. Paths are infinite; the proof matches them pointwise
and does not need totality once an infinite run is given.

## References

* Christel Baier and Joost-Pieter Katoen, *Principles of Model Checking*, MIT Press, 2008,
  Lemma 7.26 (pp. 473–474) and the implication (a) → (b) of Theorem 7.76 (pp. 517–518).
* Joost-Pieter Katoen, *Model Checking*, Lecture 15: Bisimulation Quotienting, RWTH Aachen
  University, 2019, slides 45 and 47 (the universal grammar and implication from simulation).
  https://moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019_handout_lec15.pdf
-/

public section

namespace Cslib.CTLStar

section MatchRuns

variable {S T Label : Type*} {M : LTS S Label} {N : LTS T Label} {R : S → T → Prop}

-- At index `i`, the constructed state is equipped with its relation to `run i`.
private theorem match_run (h : M.IsSimulation N R) {run : ℕ → S} (hrun : M.OmegaRun run)
    {t : T} (ht : R (run 0) t) :
    ∃ other : ℕ → T, other 0 = t ∧ N.OmegaRun other ∧ ∀ i, R (run i) (other i) := by
  have step (i : ℕ) (x : {x : T // R (run i) x}) :
      ∃ y : {y : T // R (run (i + 1)) y}, ∃ a, N.Tr x.val a y.val := by
    obtain ⟨a, ha⟩ := hrun i
    obtain ⟨y, hy, hrel⟩ := h.follow x.property ha
    exact ⟨⟨y, hrel⟩, a, hy⟩
  let matched : (i : ℕ) → {x : T // R (run i) x} :=
    Nat.rec ⟨t, ht⟩ fun i x => Classical.choose (step i x)
  exact ⟨fun i => (matched i).val, rfl,
    fun i => Classical.choose_spec (step i (matched i)), fun i => (matched i).property⟩

end MatchRuns

variable {S T Label Atom : Type*} {M : LTS S Label} {N : LTS T Label}
  {v : S → Atom → Prop} {w : T → Atom → Prop} {R : S → T → Prop}

mutual
private theorem stateSat_bisim (labels : ∀ ⦃s t⦄, R s t → ∀ a, v s a ↔ w t a)
    (bis : M.IsBisimulation N R) (φ : StateFormula Atom) {s : S} {t : T} (hst : R s t) :
    StateSat M v φ s ↔ StateSat N w φ t := by
  cases φ with
  | atom a => exact labels hst a
  | top => rfl
  | not φ => exact not_congr (stateSat_bisim labels bis φ hst)
  | and φ ψ => exact and_congr (stateSat_bisim labels bis φ hst) (stateSat_bisim labels bis ψ hst)
  | «exists» π =>
    constructor
    · rintro ⟨run, rfl, hrun, hπ⟩
      obtain ⟨other, h0, hother, hrel⟩ := match_run bis.isSimulation hrun hst
      exact ⟨other, h0, hother, (pathSat_bisim labels bis π hrel).mp hπ⟩
    · rintro ⟨other, rfl, hother, hπ⟩
      obtain ⟨run, h0, hrun, hrel⟩ := match_run bis.flip_isSimulation hother hst
      exact ⟨run, h0, hrun, (pathSat_bisim labels bis π hrel).mpr hπ⟩
  | «forall» π =>
    constructor
    · intro hs other h0 hother
      subst t
      obtain ⟨run, hs0, hrun, hrel⟩ := match_run bis.flip_isSimulation hother hst
      exact (pathSat_bisim labels bis π hrel).mp (hs run hs0 hrun)
    · intro ht run h0 hrun
      subst s
      obtain ⟨other, ht0, hother, hrel⟩ := match_run bis.isSimulation hrun hst
      exact (pathSat_bisim labels bis π hrel).mpr (ht other ht0 hother)
termination_by structural φ

private theorem pathSat_bisim (labels : ∀ ⦃s t⦄, R s t → ∀ a, v s a ↔ w t a)
    (bis : M.IsBisimulation N R) (π : PathFormula Atom) {run : ℕ → S} {other : ℕ → T}
    (hrel : ∀ i, R (run i) (other i)) : PathSat M v π run ↔ PathSat N w π other := by
  cases π with
  | state φ => exact stateSat_bisim labels bis φ (hrel 0)
  | not π => exact not_congr (pathSat_bisim labels bis π hrel)
  | and π ρ => exact and_congr (pathSat_bisim labels bis π hrel) (pathSat_bisim labels bis ρ hrel)
  | next π => exact pathSat_bisim labels bis π (fun i => hrel (i + 1))
  | «until» π ρ =>
    simp only [PathSat]
    exact exists_congr fun k => and_congr
      (pathSat_bisim labels bis ρ (fun i => hrel (i + k)))
      (forall_congr' fun j => imp_congr_right fun _ =>
        pathSat_bisim labels bis π (fun i => hrel (i + j)))
termination_by structural π
end

private theorem stateSat_sim (labels : ∀ ⦃s t⦄, R s t → ∀ a, v s a ↔ w t a)
    (sim : M.IsSimulation N R) {φ : StateFormula Atom} (hφ : φ.IsUniversal) :
    ∀ {s : S} {t : T}, R s t → StateSat N w φ t → StateSat M v φ s := by
  refine StateFormula.IsUniversal.rec
    (motive_1 := fun ψ _ => ∀ {s t}, R s t → StateSat N w ψ t → StateSat M v ψ s)
    (motive_2 := fun π _ => ∀ {run other}, (∀ i, R (run i) (other i)) →
      PathSat N w π other → PathSat M v π run)
    (fun _ => id) (fun _ => id) ?atom ?notAtom ?stateAnd ?stateDisj ?all
    ?state ?pathAnd ?pathDisj ?next ?untilCase ?release hφ
  case atom =>
    intro a s t hst
    exact (labels hst a).mpr
  case notAtom =>
    intro a s t hst
    exact (not_congr (labels hst a)).mpr
  case stateAnd =>
    intro _ _ _ _ ihφ ihψ s t hst h
    exact ⟨ihφ hst h.1, ihψ hst h.2⟩
  case stateDisj =>
    intro _ _ _ _ ihφ ihψ s t hst
    classical
    simp only [StateFormula.disj, StateSat, not_and_or, not_not]
    exact Or.imp (ihφ hst) (ihψ hst)
  case all =>
    intro _ _ ih s t hst h run h0 hrun
    subst s
    obtain ⟨other, ht0, hother, hrel⟩ := match_run sim hrun hst
    exact ih hrel (h other ht0 hother)
  case state =>
    intro _ _ ih run other hrel
    exact ih (hrel 0)
  case pathAnd =>
    intro _ _ _ _ ihπ ihρ run other hrel h
    exact ⟨ihπ hrel h.1, ihρ hrel h.2⟩
  case pathDisj =>
    intro _ _ _ _ ihπ ihρ run other hrel
    classical
    simp only [PathFormula.disj, PathSat, not_and_or, not_not]
    exact Or.imp (ihπ hrel) (ihρ hrel)
  case next =>
    intro _ _ ih run other hrel
    exact ih (fun i => hrel (i + 1))
  case untilCase =>
    intro _ _ _ _ ihπ ihρ run other hrel
    rintro ⟨k, hk, hj⟩
    exact ⟨k, ihρ (fun i => hrel (i + k)) hk,
      fun j hlt => ihπ (fun i => hrel (i + j)) (hj j hlt)⟩
  case release =>
    intro _ _ _ _ ihπ ihρ run other hrel
    simp only [pathSat_release_iff]
    intro h k
    rcases h k with hk | ⟨j, hj, hsat⟩
    · exact Or.inl (ihρ (fun i => hrel (i + k)) hk)
    · exact Or.inr ⟨j, hj, ihπ (fun i => hrel (i + j)) hsat⟩

/-- **Bisimulation preserves CTL* and simulation preserves ACTL*.** Let $M$ and $N$ be total
Kripke structures (unit-labelled transition systems with valuations) over the same atoms,
and let $R$ relate only states that agree on every atom. At any related states $s$ of $M$
and $t$ of $N$:

* If $R$ is a bisimulation, $s$ and $t$ satisfy exactly the same CTL* state formulas.
* If $R$ is a forward simulation from $M$ to $N$, every ACTL* state formula true at $t$
  is true at $s$. The universal fragment allows only literal negation and the universal
  path quantifier, with release available as the dual of until.

Satisfaction quantifies over infinite runs, with no finiteness or branching bound on either
structure. See Christel Baier and Joost-Pieter Katoen, *Principles of Model Checking*,
Lemma 7.26(a) and Theorem 7.76(a) → (b), and Joost-Pieter Katoen, *Model Checking*,
Lecture 15, slides 45 and 47 (universal syntax and preservation). -/
theorem stateSat_bisimulation_and_actlStar_simulation {M : LTS S Unit} {N : LTS T Unit}
    (_serialM : CTL.Serial M) (_serialN : CTL.Serial N)
    (labels : ∀ ⦃s t⦄, R s t → ∀ a, v s a ↔ w t a) {s : S} {t : T} (hst : R s t) :
    (M.IsBisimulation N R → ∀ φ : StateFormula Atom, StateSat M v φ s ↔ StateSat N w φ t) ∧
    (M.IsSimulation N R → ∀ φ : StateFormula Atom, φ.IsUniversal →
      StateSat N w φ t → StateSat M v φ s) :=
  ⟨fun bis φ => stateSat_bisim labels bis φ hst, fun sim _ hφ => stateSat_sim labels sim hφ hst⟩

end Cslib.CTLStar
