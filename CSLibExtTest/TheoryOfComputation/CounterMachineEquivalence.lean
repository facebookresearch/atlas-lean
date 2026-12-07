/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.CounterMachineEquivalence

@[expose] public section

/-!
# Tests for the equivalence of counter machines and computable predicates

Both directions of `counter_decidable_iff_computablePred` on concrete predicates:

* computable to counter machines: the predicate `n % 3 = 1` is counter-machine decidable;
* counter machines to computable: an explicit five-instruction program decides `0 < n`, so
  `0 < n` is a computable predicate;
* a negative instance: halting on input `0`, for codes numbered by `ℕ`, is not counter-machine
  decidable;
* a corollary using both directions: counter-machine decidable predicates are closed under
  complement.
-/

set_option autoImplicit false

namespace CSLibExtTest.TheoryOfComputation.CounterMachineEquivalence

open Cslib.Decidability Cslib.CounterMachineEquivalenceWanted

/-- The predicate `n % 3 = 1` is counter-machine decidable, from its computability. -/
theorem counterDecidable_mod_three_eq_one : CounterDecidable fun n ↦ n % 3 = 1 :=
  counter_decidable_iff_computablePred.2 ⟨inferInstance,
    (Primrec.eq.decide.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 3))
      (Primrec.const 1)).to_comp⟩

/-- A program deciding `0 < n`: if register `0` holds `0` it halts at once; otherwise it empties
register `0` in a loop (jumping back through register `1`, which holds `0`) and then increments
it. -/
def posProg : List CounterInstr :=
  [.jz 0 5, .dec 0, .jz 0 4, .jz 1 1, .inc 0]

/-- From program counter `1` with `j + 1` in register `0` and `0` in register `1`, `posProg`
halts with `1` in register `0`. -/
theorem posProg_loop (j : ℕ) : ∀ R : ℕ → ℕ, R 0 = j + 1 → R 1 = 0 → ∃ t,
    posProg.length ≤ (counterExecN posProg t ⟨1, R⟩).pc ∧
      (counterExecN posProg t ⟨1, R⟩).regs 0 = 1 := by
  induction j with
  | zero =>
    intro R h0 _
    exact ⟨3, by simp [counterExecN, counterStep, posProg, h0]⟩
  | succ j ih =>
    intro R h0 h1
    obtain ⟨t, ht⟩ := ih (Function.update R 0 (j + 1)) (by simp) (by simp [h1])
    refine ⟨3 + t, ?_⟩
    have e : counterExecN posProg 3 ⟨1, R⟩ = ⟨1, Function.update R 0 (j + 1)⟩ := by
      simp [counterExecN, counterStep, posProg, h0, h1]
    simpa only [counterExecN, Nat.add_comm 3 t, Function.iterate_add_apply,
      show (counterStep posProg)^[3] ⟨1, R⟩ = ⟨1, Function.update R 0 (j + 1)⟩ from e] using ht

/-- `posProg` decides `0 < n`. -/
theorem counterDecidable_pos : CounterDecidable fun n ↦ 0 < n := by
  rw [counterDecidable_iff]
  refine ⟨posProg, fun n ↦ ?_⟩
  rcases n with _ | m
  · exact ⟨1, by simp [counterExecN, counterStep, counterInit, posProg]⟩
  · obtain ⟨t, ht₁, ht₂⟩ := posProg_loop m (counterInit [m + 1]).regs (by simp [counterInit])
      (by simp [counterInit])
    refine ⟨1 + t, ?_⟩
    have e : counterExecN posProg 1 (counterInit [m + 1]) = ⟨1, (counterInit [m + 1]).regs⟩ := by
      simp [counterExecN, counterStep, counterInit, posProg]
    simp only [counterExecN, Nat.add_comm 1 t, Function.iterate_add_apply] at e ⊢
    rw [e]
    exact ⟨ht₁, by rw [ite_eq_left (Nat.succ_pos m)]; exact ht₂⟩

/-- Hence `0 < n` is a computable predicate, read off the explicit program. -/
theorem computablePred_pos : ComputablePred fun n ↦ 0 < n :=
  counter_decidable_iff_computablePred.1 counterDecidable_pos

/-- Halting on input `0`, for codes numbered by `ℕ`, is not counter-machine decidable. -/
theorem not_counterDecidable_halting :
    ¬CounterDecidable fun n ↦
      (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code n) 0).Dom := by
  intro h
  obtain ⟨D, hc⟩ := counter_decidable_iff_computablePred.1 h
  refine ComputablePred.halting_problem 0
    (ComputablePred.of_eq ⟨fun c ↦ D (Encodable.encode c), hc.comp Computable.encode⟩ ?_)
  intro c
  simp

/-- Counter-machine decidable predicates are closed under complement. -/
theorem counterDecidable_not {P : ℕ → Prop} (h : CounterDecidable P) :
    CounterDecidable fun n ↦ ¬P n :=
  counter_decidable_iff_computablePred.2 (counter_decidable_iff_computablePred.1 h).not

/-- The complement of `n % 3 = 1` is counter-machine decidable. -/
example : CounterDecidable fun n ↦ ¬n % 3 = 1 :=
  counterDecidable_not counterDecidable_mod_three_eq_one

end CSLibExtTest.TheoryOfComputation.CounterMachineEquivalence
