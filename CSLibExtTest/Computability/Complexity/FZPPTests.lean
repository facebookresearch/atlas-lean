/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.FZPP
import CSLibExt.Computability.Circuit.RandomGuess
import CSLibExt.Logics.Propositional.CookReckhowProperties

/-! # Tests for `FZPPWithOracle` and `random_guess_avoids` -/

namespace CSLibExtTest.Computability.Complexity.FZPPTests

open Cslib.SearchProblemsWanted Cslib.Complexity.Classes Cslib.Circuits

/-- A search relation without solutions is in `FZPP^O` for every oracle: the machine answering
`⊥` on every input works. -/
example (O : List Bool → Bool) : (fun _ _ => false : SearchRel) ∈ FZPPWithOracle O := by
  refine ⟨0, 0, fun _ => [], fun _ => none, Cslib.Complexity.isPolyTime_const _,
    Cslib.Complexity.isPolyTime_const _, fun x => ⟨fun ρ y h => ?_, fun ⟨y, hy⟩ => ?_⟩⟩
  · simp [evalOracle] at h
  · simp at hy

/-- A machine whose final answer is constant answers it on every run. -/
theorem evalOracle_const_final {α β : Type} (cap : ℕ)
    (nextQ : List Bool × List (List Bool × α) → List Bool) (b : β) (O : List Bool → α)
    (x : List Bool) (fuel : ℕ) (hist : List (List Bool × α)) :
    evalOracle cap nextQ (fun _ => b) O x fuel hist = b := by
  induction fuel generalizing hist with
  | zero => rfl
  | succ fuel ih =>
    simp only [evalOracle]
    split_ifs
    · exact ih _
    · rfl

/-- The success condition is not met by the machine that always fails: if the always-`⊥` machine
witnessed membership of `R`, then `R` would have no solutions. -/
example (O : List Bool → Bool) (R : SearchRel) (p q : Polynomial ℕ)
    (h : ∀ x : List Bool,
      (∃ y : List Bool, R x y = true) →
        2 ^ (p.eval x.length) ≤ 2 * Set.ncard {ρ : Fin (p.eval x.length) → Bool |
          (evalOracle (q.eval x.length) (fun _ => []) (fun _ => (none : Option (List Bool))) O
            (MetaMathlibExt.BitstringEncoding.bitEncode (x, List.ofFn ρ))
            (p.eval x.length) []).isSome}) :
    ∀ x y, R x y = false := by
  intro x y
  by_contra hne
  have := h x ⟨y, by simpa using hne⟩
  simp only [evalOracle_const_final, Option.isSome_none, Bool.false_eq_true, Set.ofPred_false,
    Set.ncard_empty, mul_zero] at this
  have hpos := Nat.two_pow_pos (p.eval x.length)
  omega

/-- The duplicating circuit `x ↦ (x, x)` from one input to two outputs: a random guess avoids its
range with probability at least `1/2`. -/
example (σ : Signature.{0}) (ι : Interpretation σ Bool) :
    2 ^ 2 ≤ 2 * {y : Fin 2 → Bool |
      ∀ x, (Circuit.wiring σ (fun _ : Fin 2 => (0 : Fin 1))).eval ι x ≠ y}.ncard :=
  (Cslib.RangeAvoidanceWanted.random_guess_avoids ι _ (by norm_num)).2.1

end CSLibExtTest.Computability.Complexity.FZPPTests
