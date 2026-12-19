/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem

/-!
# Quotienting inputs by their effects

Two input values can share a label when their updates agree at every state. Taking this
quotient changes neither the state space nor the set of possible state trajectories. A
quotient input stream can be lifted by taking a representative at each time, without
needing a default input value.
-/

@[expose] public section

namespace ControlTheory

variable {X U : Type*}

/-- The equivalence relation on inputs that identifies equal one-step effects. -/
def inputEffectSetoid (S : Cslib.FLTS X U) : Setoid U where
  r a b := ∀ x, S.tr x a = S.tr x b
  iseqv := ⟨fun _ _ => rfl, fun h x => (h x).symm, fun h₁ h₂ x => (h₁ x).trans (h₂ x)⟩

/-- Label an input by its class of equal effects. -/
def inputEffectClass (S : Cslib.FLTS X U) (a : U) : Quotient (inputEffectSetoid S) :=
  Quotient.mk (inputEffectSetoid S) a

/-- Two labels agree exactly when no starting state distinguishes their one-step effects. -/
theorem inputEffectClass_eq_iff (S : Cslib.FLTS X U) (a b : U) :
    inputEffectClass S a = inputEffectClass S b ↔ ∀ x, S.tr x a = S.tr x b :=
  ⟨Quotient.exact, fun h => @Quotient.sound U (inputEffectSetoid S) a b h⟩

/-- Replace inputs by their effect labels, leaving states unchanged. -/
def quotientInputs (S : Cslib.FLTS X U) : Cslib.FLTS X (Quotient (inputEffectSetoid S)) where
  tr x := Quotient.lift (S.tr x) fun _ _ equal => equal x

/-- Updating with an effect label gives the original update on any representative. -/
theorem quotientInputs_tr_class (S : Cslib.FLTS X U) (x : X) (a : U) :
    (quotientInputs S).tr x (inputEffectClass S a) = S.tr x a := rfl

/-- Labelling every input preserves the whole state trajectory. -/
theorem trajectory_quotientInputs (S : Cslib.FLTS X U) (x : X) (input : ℕ → U) :
    trajectory (quotientInputs S) x (fun n => inputEffectClass S (input n)) =
      trajectory S x input := by
  funext n
  induction n with
  | zero => simp only [trajectory_zero]
  | succ n ih => simp only [trajectory_succ, ih, quotientInputs_tr_class]

/-- A stream of effect labels can be lifted without changing its state trajectory. -/
theorem exists_lift_quotientInputs (S : Cslib.FLTS X U) (x : X)
    (input : ℕ → Quotient (inputEffectSetoid S)) :
    ∃ original : ℕ → U, (∀ n, inputEffectClass S (original n) = input n) ∧
      trajectory S x original = trajectory (quotientInputs S) x input := by
  let original (n : ℕ) := (input n).out
  have represents (n : ℕ) : inputEffectClass S (original n) = input n :=
    Quotient.out_eq (input n)
  exact ⟨original, represents, (trajectory_quotientInputs S x original).symm.trans
    (congrArg (trajectory (quotientInputs S) x) (funext represents))⟩

/-- The original and quotient systems realize exactly the same state streams. -/
theorem exists_trajectory_quotientInputs_iff (S : Cslib.FLTS X U) (x : X) (run : ℕ → X) :
    (∃ input, trajectory (quotientInputs S) x input = run) ↔
      ∃ input, trajectory S x input = run := by
  constructor
  · rintro ⟨input, h⟩
    obtain ⟨original, _, same⟩ := exists_lift_quotientInputs S x input
    exact ⟨original, same.trans h⟩
  · rintro ⟨input, h⟩
    exact ⟨fun n => inputEffectClass S (input n), (trajectory_quotientInputs S x input).trans h⟩

/-- Equivalent inputs give identical constant-input runs from every start; the converse
already follows by comparing time one at each start. -/
theorem inputEffectClass_eq_iff_constant_runs (S : Cslib.FLTS X U) (a b : U) :
    inputEffectClass S a = inputEffectClass S b ↔
      ∀ x, trajectory S x (fun _ => a) = trajectory S x (fun _ => b) := by
  rw [inputEffectClass_eq_iff]
  constructor
  · intro effects x
    funext n
    induction n with
    | zero => simp only [trajectory_zero]
    | succ n ih =>
      rw [trajectory_succ S x (fun _ => a) n, trajectory_succ S x (fun _ => b) n, ih]
      exact effects _
  · intro runs x
    have one := congrFun (runs x) (0 + 1)
    simpa only [trajectory_succ, trajectory_zero] using one

end ControlTheory
