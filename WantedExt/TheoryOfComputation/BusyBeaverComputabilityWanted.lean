/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.BusyBeaver
public import Mathlib.Computability.Partrec

@[expose] public section

namespace Cslib.BusyBeaverComputabilityWanted

open Cslib.BusyBeaver

/-- **Busy Beaver machines compute every computable function in unary.**
For every total computable `F : ℕ → ℕ`, one binary machine with at least one
working state appends the unary representation of `F x` after a blank cell
following the input block. Unary represents `y` by `y + 1` consecutive ones.
For every input, head position, and admissible tape, the machine starts in
its initial state, halts without scanning left of the input's blank delimiter,
preserves all cells up to the initial head position at termination, and leaves
its head on the output's rightmost one, with every cell to its right blank.
The tape strictly left of the input delimiter is unrestricted.

Sources: ATLAS, "Busy Beaver machines compute every computable function in unary";
S. C. Kleene, *Introduction to Metamathematics* (1952), Chapter XIII;
T. Radó, "On non-computable functions", *Bell System Technical Journal*
41(3):877–884 (1962), Section V, p. 881. -/
theorem_wanted exists_machine_computes_unary_wanted :
    ∀ (F : ℕ → ℕ) (_hF : Computable F),
      ∃ (C : ℕ) (M : Machine C), 1 ≤ C ∧
        ∀ (x : ℕ) (h : ℤ) (tape : ℤ → Fin 2)
          (_hInput : ∀ i : ℤ, h - (x : ℤ) ≤ i → i ≤ h → tape i = 1)
          (_hDelimiter : tape (h - (x : ℤ) - 1) = 0)
          (_hBlank : ∀ i : ℤ, h < i → tape i = 0),
          let c₀ : Config C := ⟨initialState C, h, tape⟩
          let r : ℕ → Config C := fun s => (step M)^[s] c₀
          ∃ t : ℕ,
            (r t).state = none ∧
            (∀ s : ℕ, s ≤ t → h - (x : ℤ) - 1 ≤ (r s).head) ∧
            (∀ i : ℤ, i ≤ h → (r t).tape i = tape i) ∧
            (r t).tape (h + 1) = 0 ∧
            (∀ i : ℤ, h + 2 ≤ i → i ≤ h + (F x : ℤ) + 2 → (r t).tape i = 1) ∧
            (∀ i : ℤ, h + (F x : ℤ) + 2 < i → (r t).tape i = 0) ∧
            (r t).head = h + (F x : ℤ) + 2

end Cslib.BusyBeaverComputabilityWanted
