/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.Turing.TimeVerification.Models
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.NNReal.Defs

/-! # Time-bound verification problems for deterministic Turing machines -/

@[expose] public section

open scoped NNReal

namespace Cslib.Turing.TimeVerification

/-- A multi-tape machine runs in time `T(n)` if every input has a halting integer clock
at most `T` at the input's length. Both accepting and rejecting executions count.
The bound need not be monotone or computable; the empty input is included.

Source: D. Gajser, [*Verifying Time Complexity of Deterministic Turing Machines*](https://arxiv.org/abs/1307.3648v2), §2, “Models used”, p. 2. -/
def MultiTape.RunsInTime (M : MultiTape) (T : ℕ → ℝ≥0) : Prop :=
  ∀ w : List M.signature.Input, ∃ (n : ℕ) (b : Bool),
    (n : ℝ) ≤ T w.length ∧ M.evalSteps w n = some b

/-- A one-tape machine runs in time `T(n)` if every input has a halting integer clock
at most `T` at the input's length. Accepting and rejecting executions both count.
The bound is arbitrary and the empty input is included.

Source: D. Gajser, [*Verifying Time Complexity of Deterministic Turing Machines*](https://arxiv.org/abs/1307.3648v2), §2, “Models used”, p. 2. -/
def OneTape.RunsInTime (M : OneTape) (T : ℕ → ℝ≥0) : Prop :=
  ∀ w : List M.signature.Input, ∃ (n : ℕ) (b : Bool),
    (n : ℝ) ≤ T w.length ∧ M.evalSteps w n = some b

/-- The set of multi-tape machines that run within a fixed time bound `T`.

Source: D. Gajser, [*Verifying Time Complexity of Deterministic Turing Machines*](https://arxiv.org/abs/1307.3648v2), §2, “Definitions of problems”, p. 4. -/
def HALT (T : ℕ → ℝ≥0) : Set MultiTape := {M | M.RunsInTime T}

/-- The set of one-tape machines that run within a fixed time bound `T`.

Source: D. Gajser, [*Verifying Time Complexity of Deterministic Turing Machines*](https://arxiv.org/abs/1307.3648v2), §2, “Definitions of problems”, p. 4. -/
def HALT₁ (T : ℕ → ℝ≥0) : Set OneTape := {M | M.RunsInTime T}

/-- The set of multi-tape machines for which a single member of `F` bounds the runtime
on every input. The chosen bound may depend on the machine, not on the input.

Source: D. Gajser, [*Verifying Time Complexity of Deterministic Turing Machines*](https://arxiv.org/abs/1307.3648v2), §2, “Definitions of problems”, pp. 4–5. -/
def HALTClass (F : Set (ℕ → ℝ≥0)) : Set MultiTape := ⋃ T ∈ F, HALT T

/-- The set of one-tape machines for which a single member of `F` bounds the runtime
on every input. The chosen bound may depend on the machine, not on the input.

Source: D. Gajser, [*Verifying Time Complexity of Deterministic Turing Machines*](https://arxiv.org/abs/1307.3648v2), §2, “Definitions of problems”, pp. 4–5. -/
def HALT₁Class (F : Set (ℕ → ℝ≥0)) : Set OneTape := ⋃ T ∈ F, HALT₁ T

/-- The class of nonnegative real-valued functions bounded by a positive constant
multiple of `T` at all sufficiently large lengths. This is a class of bounds,
not a class of languages.

Source: D. Gajser, [*Verifying Time Complexity of Deterministic Turing Machines*](https://arxiv.org/abs/1307.3648v2), §2, “Basic notation” and “Definitions of problems”, pp. 2, 5. -/
def bigOBounds (T : ℕ → ℝ≥0) : Set (ℕ → ℝ≥0) :=
  {f | ∃ (c : ℝ≥0) (_ : 0 < c) (n₀ : ℕ), ∀ n ≥ n₀, f n ≤ c * T n}

/-- For a supplied injective encoding of instances in a finite numbered alphabet,
a problem is decidable when a multi-tape machine halts on every valid encoding and
accepts exactly those of the yes-instances. Inputs outside the encoding's image
are not constrained. Injectivity alone does not guarantee an effective encoding.

Source: D. Gajser, [*Verifying Time Complexity of Deterministic Turing Machines*](https://arxiv.org/abs/1307.3648v2), §2, “Decidability” and footnote 5, p. 4. -/
def DecidableUnder {α : Type*} {a : ℕ} (encode : α ↪ List (Fin (a + 1)))
    (yes : Set α) : Prop :=
  ∃ (D : MultiTape) (h : a + 1 = D.signature.inputExtra + 1),
    ∀ x, ∃ (n : ℕ) (b : Bool),
      D.evalSteps ((encode x).map (Fin.cast h)) n = some b ∧ (b = true ↔ x ∈ yes)

/-- An exact real time bound for a multi-tape machine is equivalent to its
integer floor, input by input.

Source: D. Gajser, [*Verifying Time Complexity of Deterministic Turing Machines*](https://arxiv.org/abs/1307.3648v2), §2, “Basic notation” and “Models used”, p. 2.

Derived here by comparing an integer clock with the budget and its floor. -/
theorem MultiTape.runsInTime_iff_floor (M : MultiTape) (T : ℕ → ℝ≥0) :
    M.RunsInTime T ↔ ∀ w : List M.signature.Input, ∃ (n : ℕ) (b : Bool),
      n ≤ ⌊(T w.length : ℝ)⌋₊ ∧ M.evalSteps w n = some b := by
  unfold MultiTape.RunsInTime
  simp only [Nat.le_floor_iff (NNReal.coe_nonneg _)]

/-- An exact real time bound for a one-tape machine is equivalent to its
integer floor, input by input.

Source: D. Gajser, [*Verifying Time Complexity of Deterministic Turing Machines*](https://arxiv.org/abs/1307.3648v2), §2, “Basic notation” and “Models used”, p. 2.

Derived here by comparing an integer clock with the budget and its floor. -/
theorem OneTape.runsInTime_iff_floor (M : OneTape) (T : ℕ → ℝ≥0) :
    M.RunsInTime T ↔ ∀ w : List M.signature.Input, ∃ (n : ℕ) (b : Bool),
      n ≤ ⌊(T w.length : ℝ)⌋₊ ∧ M.evalSteps w n = some b := by
  unfold OneTape.RunsInTime
  simp only [Nat.le_floor_iff (NNReal.coe_nonneg _)]

end Cslib.Turing.TimeVerification
