/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logics.CTLStarFreshAtom
import CSLibExt.Logics.CTLStarSemantics

namespace Cslib.CTLStar.Tests

-- `false` can stay or move to `true`; `true` can only stay.
private def model : LTS Bool Unit where
  Tr := fun s _ t => s = false ∨ t = true

private def valuation (s a : Bool) : Prop := s = a

private def ψ : StateFormula Bool := .not (.atom true)

private def extended (s : Bool) (a : Option Bool) : Prop :=
  a.elim (StateSat model valuation ψ s) (valuation s)

private theorem ψ_iff (s : Bool) : StateSat model valuation ψ s ↔ s = false := by
  rw [ψ, stateSat_not_atom_iff]
  cases s <;> simp [valuation]

private theorem fresh_iff (s : Bool) : StateSat model extended (.atom none) s ↔ s = false := by
  rw [stateSat_atom_iff]
  exact ψ_iff s

private def stateTest : StateFormula Bool := .exists (.next (.state ψ))

private theorem stateTest_replaced : stateTest.replaceStateSubformula ψ =
    .exists (.next (.state (.atom none))) := by
  have h : StateFormula.exists (.next (.state ψ)) ≠ ψ := by unfold ψ; nofun
  simp only [stateTest, StateFormula.replaceStateSubformula_of_ne h]
  simp only [PathFormula.replaceStateSubformula_eq, StateFormula.replaceStateSubformula_self]

-- Both occurrences are replaced wholesale, including the occurrence under `next`.
example : (PathFormula.until (.state ψ) (.next (.state ψ))).replaceStateSubformula ψ =
    .until (.state (.atom none)) (.next (.state (.atom none))) := by
  simp only [PathFormula.replaceStateSubformula_eq, StateFormula.replaceStateSubformula_self]

-- A formula without the selected subformula is just re-embedded into the larger alphabet.
example : (StateFormula.atom false).replaceStateSubformula ψ = .atom (some false) := by
  exact StateFormula.replaceStateSubformula_of_ne (by unfold ψ; nofun)

private theorem existsNext_iff {Atom : Type} {v : Bool → Atom → Prop} {θ : StateFormula Atom}
    (hθ : ∀ t, StateSat model v θ t ↔ t = false) (s : Bool) :
    StateSat model v (.exists (.next (.state θ))) s ↔ s = false := by
  rw [stateSat_exists_unit_iff]
  simp only [pathSat_next, pathSat_state_shift, hθ]
  constructor
  · rintro ⟨run, h0, hstep, h1⟩
    have h : run 0 = false ∨ run 1 = true := hstep 0
    exact h0.symm.trans (h.resolve_right (by simp [h1]))
  · rintro rfl
    exact ⟨fun _ => false, rfl, fun _ => Or.inl rfl, rfl⟩

-- Compute the truth table of the quantified state formula before and after replacement.
example (s : Bool) : StateSat model valuation stateTest s ↔ s = false := existsNext_iff ψ_iff s

example (s : Bool) : StateSat model extended (stateTest.replaceStateSubformula ψ) s ↔ s = false := by
  rw [stateTest_replaced]
  exact existsNext_iff fresh_iff s

private def pathTest : PathFormula Bool := .until (.state ψ) (.state (.atom true))

private theorem pathTest_replaced : pathTest.replaceStateSubformula ψ =
    .until (.state (.atom none)) (.state (.atom (some true))) := by
  have h : StateFormula.atom true ≠ ψ := by unfold ψ; nofun
  simp only [pathTest, PathFormula.replaceStateSubformula_eq, StateFormula.replaceStateSubformula_self,
    StateFormula.replaceStateSubformula_of_ne h]

-- The target must actually be reached. A first `true` is an until witness, since all
-- earlier states are `false`; in particular the witness may be zero.
private theorem until_iff {Atom : Type} {v : Bool → Atom → Prop} {θ χ : StateFormula Atom}
    (hθ : ∀ t, StateSat model v θ t ↔ t = false) (hχ : ∀ t, StateSat model v χ t ↔ t = true)
    (run : ℕ → Bool) : PathSat model v (.until (.state θ) (.state χ)) run ↔ ∃ k, run k = true := by
  simp only [pathSat_state_until_iff, hθ, hχ]
  constructor
  · rintro ⟨k, hk, _⟩
    exact ⟨k, hk⟩
  · intro hr
    refine ⟨Nat.find hr, Nat.find_spec hr, fun j hj => ?_⟩
    cases h : run j with
    | false => rfl
    | true => exact (Nat.find_min hr hj h).elim

private theorem old_atom_iff (s : Bool) : StateSat model valuation (.atom true) s ↔ s = true :=
  stateSat_atom_iff _ _

private theorem retained_atom_iff (s : Bool) :
    StateSat model extended (.atom (some true)) s ↔ s = true := stateSat_atom_iff _ _

private def jump : ℕ → Bool
  | 0 => false
  | _ + 1 => true

-- The one-step witness, zero-step witness, and a path with no until witness.
example : PathSat model valuation pathTest jump ∧
    PathSat model valuation pathTest (fun _ => true) ∧
    ¬PathSat model valuation pathTest (fun _ => false) := by
  simp only [pathTest, until_iff ψ_iff old_atom_iff]
  exact ⟨⟨1, rfl⟩, ⟨0, trivial⟩, fun ⟨_, h⟩ => Bool.noConfusion h⟩

example : PathSat model extended (pathTest.replaceStateSubformula ψ) jump ∧
    PathSat model extended (pathTest.replaceStateSubformula ψ) (fun _ => true) ∧
    ¬PathSat model extended (pathTest.replaceStateSubformula ψ) (fun _ => false) := by
  simp only [pathTest_replaced, until_iff fresh_iff retained_atom_iff]
  exact ⟨⟨1, rfl⟩, ⟨0, trivial⟩, fun ⟨_, h⟩ => Bool.noConfusion h⟩

private def guardedUntil : PathFormula Bool :=
  .until (.state (.forall (.next (.state ψ)))) (.state (.atom true))

-- The target holds at 1, but fails at 0. The `jump` run also refutes the guard at 0,
-- since it reaches `true` in one step, where the guard's embedded state formula fails.
private theorem guardedUntil_jump {Atom : Type} {v : Bool → Atom → Prop}
    {θ : StateFormula Atom} {a : Atom}
    (hθ : ∀ s, StateSat model v θ s ↔ s = false)
    (ha : ∀ s, StateSat model v (.atom a) s ↔ s = true) :
    StateSat model v (.atom a) (jump 1) ∧
      ¬PathSat model v (.until (.state (.forall (.next (.state θ)))) (.state (.atom a))) jump := by
  refine ⟨(ha _).mpr rfl, ?_⟩
  simp only [pathSat_state_until_iff, ha]
  rintro ⟨k, hk, hprefix⟩
  cases k with
  | zero => exact Bool.noConfusion hk
  | succ k =>
      have hguard := hprefix 0 (Nat.zero_lt_succ k)
      rw [stateSat_forall_unit_iff] at hguard
      have hnext := hguard jump rfl (fun _ => Or.inr rfl)
      rw [pathSat_next, pathSat_state_shift] at hnext
      exact Bool.noConfusion ((hθ _).mp hnext)

example : StateSat model valuation (.atom true) (jump 1) ∧
    ¬PathSat model valuation guardedUntil jump :=
  guardedUntil_jump ψ_iff old_atom_iff

example : StateSat model extended (.atom (some true)) (jump 1) ∧
    ¬PathSat model extended (guardedUntil.replaceStateSubformula ψ) jump := by
  have hguard : StateFormula.forall (.next (.state ψ)) ≠ ψ := by unfold ψ; nofun
  have hatom : StateFormula.atom true ≠ ψ := by unfold ψ; nofun
  simp only [guardedUntil, PathFormula.replaceStateSubformula_eq,
    StateFormula.replaceStateSubformula_of_ne hguard,
    StateFormula.replaceStateSubformula_self, StateFormula.replaceStateSubformula_of_ne hatom]
  exact guardedUntil_jump fresh_iff retained_atom_iff

-- Clients of both branches of the public theorem, in addition to the independent checks.
example : StateSat model extended (stateTest.replaceStateSubformula ψ) false :=
  ((stateSat_pathSat_replace_state_subformula model valuation ψ).1 stateTest false).mp
    ((existsNext_iff ψ_iff false).mpr rfl)

example : PathSat model extended (pathTest.replaceStateSubformula ψ) jump :=
  ((stateSat_pathSat_replace_state_subformula model valuation ψ).2 pathTest jump).mp
    ((until_iff ψ_iff old_atom_iff jump).mpr ⟨1, rfl⟩)

end Cslib.CTLStar.Tests
