/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.CTLStar.Basic

/-!
# Universal CTL* and state-run semantics

The universal fragment is a syntactic predicate on the existing CTL* formulas. Disjunction,
falsity and release are represented by their Boolean dual encodings, so the fragment uses the
existing satisfaction relation. The semantic rules expose literals, release, until, and path
quantification on unit-labelled transition systems without requiring clients to unfold satisfaction.

## References

* Joost-Pieter Katoen, *Model Checking*, Lecture 15: Bisimulation Quotienting,
  RWTH Aachen University, 2019, slide 45 (universal CTL* grammar).
  https://moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019_handout_lec15.pdf
-/

@[expose] public section

namespace Cslib

/-- **Seriality from unit-labelled steps.** If every state has a successor by the unique
unit-labelled transition, then the transition system is serial. -/
theorem CTL.serial_of_unit_step {State : Type*} {M : LTS State Unit}
    (h : ∀ s, ∃ t, M.Tr s () t) : CTL.Serial M := by
  intro s
  obtain ⟨t, ht⟩ := h s
  exact ⟨(), t, ht⟩

namespace CTLStar

variable {Atom : Type*}

/-- **State disjunction.** The CTL* state formula encoding $\varphi \lor \psi$ as
$\neg(\neg \varphi \land \neg \psi)$. -/
def StateFormula.disj (φ ψ : StateFormula Atom) : StateFormula Atom :=
  .not (.and (.not φ) (.not ψ))

/-- **Path disjunction.** The CTL* path formula encoding $\pi \lor \rho$ as
$\neg(\neg \pi \land \neg \rho)$. -/
def PathFormula.disj (π ρ : PathFormula Atom) : PathFormula Atom :=
  .not (.and (.not π) (.not ρ))

/-- **Release.** The CTL* path formula encoding $\pi\,\mathsf{R}\,\rho$ as
$\neg(\neg\pi\,\mathsf{U}\,\neg\rho)$. -/
def PathFormula.release (π ρ : PathFormula Atom) : PathFormula Atom :=
  .not (.until (.not π) (.not ρ))

mutual
/-- **Universal CTL* state formulas.** The allowed state constructors are truth, falsity,
positive and negative atomic literals, conjunction, disjunction, and universal quantification
of a universal path formula. Falsity is encoded as negated truth. The negations implementing
falsity and disjunction are not general formula negation rules. -/
inductive StateFormula.IsUniversal : StateFormula Atom → Prop
  | top : StateFormula.IsUniversal .top
  | bot : StateFormula.IsUniversal (.not .top)
  | atom (a : Atom) : StateFormula.IsUniversal (.atom a)
  | notAtom (a : Atom) : StateFormula.IsUniversal (.not (.atom a))
  | and {φ ψ} : StateFormula.IsUniversal φ → StateFormula.IsUniversal ψ →
      StateFormula.IsUniversal (.and φ ψ)
  | disj {φ ψ} : StateFormula.IsUniversal φ → StateFormula.IsUniversal ψ →
      StateFormula.IsUniversal (φ.disj ψ)
  | forall {π} : PathFormula.IsUniversal π → StateFormula.IsUniversal (.forall π)

/-- **Universal CTL* path formulas.** The allowed path constructors are a universal state
formula at the current position, conjunction, disjunction, next, strong until and release.
Disjunction and release use their CTL* dual encodings. -/
inductive PathFormula.IsUniversal : PathFormula Atom → Prop
  | state {φ} : StateFormula.IsUniversal φ → PathFormula.IsUniversal (.state φ)
  | and {π ρ} : PathFormula.IsUniversal π → PathFormula.IsUniversal ρ →
      PathFormula.IsUniversal (.and π ρ)
  | disj {π ρ} : PathFormula.IsUniversal π → PathFormula.IsUniversal ρ →
      PathFormula.IsUniversal (π.disj ρ)
  | next {π} : PathFormula.IsUniversal π → PathFormula.IsUniversal (.next π)
  | until {π ρ} : PathFormula.IsUniversal π → PathFormula.IsUniversal ρ →
      PathFormula.IsUniversal (.until π ρ)
  | release {π ρ} : PathFormula.IsUniversal π → PathFormula.IsUniversal ρ →
      PathFormula.IsUniversal (π.release ρ)
end

variable {State Label : Type*} {M : LTS State Label} {v : State → Atom → Prop}

/-- **Atomic satisfaction.** An atom holds at a state exactly when it is true in the valuation
at that state. -/
theorem stateSat_atom_iff (a : Atom) (s : State) :
    StateSat M v (.atom a) s ↔ v s a := Iff.rfl

/-- **Negative literal satisfaction.** A negated atom holds exactly when that atom is false in
the valuation at the state. -/
theorem stateSat_not_atom_iff (a : Atom) (s : State) :
    StateSat M v (.not (.atom a)) s ↔ ¬v s a := Iff.rfl

/-- **Until for embedded state formulas.** On a state sequence, $\varphi\,\mathsf U\,\psi$,
with state formulas as operands, holds exactly when $\psi$ holds at some index $k$ and $\varphi$
holds at every index strictly before $k$. The sequence need not be a valid run. -/
theorem pathSat_state_until_iff (φ ψ : StateFormula Atom) (run : ℕ → State) :
    PathSat M v (.until (.state φ) (.state ψ)) run ↔
      ∃ k, StateSat M v ψ (run k) ∧ ∀ j, j < k → StateSat M v φ (run j) := by
  simp only [PathSat, shiftSeq_apply_zero]

/-- **Release satisfaction.** Release $\pi\,\mathsf R\,\rho$ holds on a state sequence iff at every
index $k$, either $\rho$ holds on the suffix from $k$ or $\pi$ holds on a suffix from a strictly
earlier index. The sequence need not be a valid run. -/
theorem pathSat_release_iff (π ρ : PathFormula Atom) (run : ℕ → State) :
    PathSat M v (π.release ρ) run ↔
      ∀ k, PathSat M v ρ (Semantics.shiftSeq run k) ∨
        ∃ j, j < k ∧ PathSat M v π (Semantics.shiftSeq run j) := by
  classical
  simp [PathFormula.release, PathSat, or_iff_not_imp_left]

variable {K : LTS State Unit}

/-- **Existential quantification on an unlabelled system.** On a unit-labelled transition
system, $\mathsf E\,\pi$ holds at $s$ iff there is a sequence starting at $s$ with a transition
between each pair of successive states on which $\pi$ holds. -/
theorem stateSat_exists_unit_iff (π : PathFormula Atom) (s : State) :
    StateSat K v (.exists π) s ↔
      ∃ run, run 0 = s ∧ (∀ i, K.Tr (run i) () (run (i + 1))) ∧ PathSat K v π run := by
  constructor
  · rintro ⟨run, h0, hrun, hπ⟩
    refine ⟨run, h0, ?_, hπ⟩
    intro i
    obtain ⟨a, ha⟩ := hrun i
    cases a
    exact ha
  · rintro ⟨run, h0, hrun, hπ⟩
    exact ⟨run, h0, fun i => ⟨(), hrun i⟩, hπ⟩

/-- **Universal quantification on an unlabelled system.** On a unit-labelled transition
system, $\mathsf A\,\pi$ holds at $s$ iff $\pi$ holds on every sequence starting at $s$ with a
transition between each pair of successive states. -/
theorem stateSat_forall_unit_iff (π : PathFormula Atom) (s : State) :
    StateSat K v (.forall π) s ↔
      ∀ run, run 0 = s → (∀ i, K.Tr (run i) () (run (i + 1))) → PathSat K v π run := by
  constructor
  · intro h run h0 hrun
    exact h run h0 fun i => ⟨(), hrun i⟩
  · intro h run h0 hrun
    apply h run h0
    intro i
    obtain ⟨a, ha⟩ := hrun i
    cases a
    exact ha

end CTLStar
end Cslib
