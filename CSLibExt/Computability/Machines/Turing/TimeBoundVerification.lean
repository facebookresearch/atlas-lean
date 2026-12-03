/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.Turing.MultiTape.Code
public import CSLibExt.Computability.Machines.Turing.MultiTape.TimeSpace
public import Cslib.Computability.Machines.Turing.SingleTape.Deterministic
public import Mathlib.Basic.NNReal.Defs

/-!
# Running-time verification predicates for Turing machines

Following Gajser, a bound assigns a budget to each input length, and every input must halt
within its budget. There is no monotonicity or computability assumption on the bound. For a
class of bounds, a single member of the class must bound the machine on all inputs.

## Model conventions

These are predicates for the CSLib models, not identifications with Gajser's machines. Both
models start in a nonhalting state and count the transition into their single halting state.
For `SingleTapeTM`, input words range over the entire nonblank alphabet, the head may stay put,
and no condition is imposed on the final tape. Unlike Gajser's multi-tape machine, CSLib's has
a clamped read-only input head and a write-only output tape, in addition to its two-way infinite
work tapes. We ignore the output when checking halting. Each `MultiTapeTM.Code k` is a binary
table with `k` work tapes, whose run visits only finitely many states and whose numeric encoding
is injective on tables; distinct tables can denote the same machine. No encoding of CSLib
single-tape machines or correspondence to Gajser's machine encodings is asserted here.

## References

- D. Gajser, *Verifying time complexity of Turing machines*, Theoretical Computer Science
  600:86–97 (2015), [arXiv:1307.3648v2](https://arxiv.org/abs/1307.3648v2), §§1–2.
-/

@[expose] public section

open scoped NNReal
open Relation

namespace Cslib.Turing.SingleTapeTM

variable {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]

/-- **Bounded single-tape halting.** The deterministic machine `tm` halts within `steps` on `w`
if its initial configuration on `w` reaches a configuration with no next state in at most
`steps` transitions. The transition into the halting state counts, and the final tape is
unrestricted. -/
def HaltsWithinTime (tm : SingleTapeTM Symbol) (w : List Symbol) (steps : ℕ) : Prop :=
  ∃ c : tm.Cfg, RelatesWithinSteps tm.TransitionRelation (tm.initCfg w) c steps ∧ c.state = none

/-- A single-tape machine starts in a nonhalting state, so zero steps cannot suffice. -/
theorem not_haltsWithinTime_zero (tm : SingleTapeTM Symbol) (w : List Symbol) :
    ¬tm.HaltsWithinTime w 0 := by
  rintro ⟨c, h, hc⟩
  rw [← h.zero] at hc
  cases hc

/-- **Uniform single-tape time bound.** A deterministic single-tape machine is time bounded
by `t` if on every input word `w` it halts within `t w.length` transitions. -/
def TimeBoundedBy (tm : SingleTapeTM Symbol) (t : ℕ → ℕ) : Prop :=
  ∀ w, tm.HaltsWithinTime w (t w.length)

/-- **Real single-tape time bound.** A deterministic single-tape machine satisfies a fixed
nonnegative real time bound `t` if it halts on every word of length `n` in at most the natural
floor of `t n` transitions. No regularity assumption on `t` is required. -/
def TimeBoundedByReal (tm : SingleTapeTM Symbol) (t : ℕ → ℝ≥0) : Prop :=
  tm.TimeBoundedBy fun n ↦ ⌊(t n : ℝ)⌋₊

/-- Flooring a nonnegative real budget does not change the comparison with the number of
transitions of a single-tape run. -/
theorem timeBoundedByReal_iff (tm : SingleTapeTM Symbol) (t : ℕ → ℝ≥0) :
    tm.TimeBoundedByReal t ↔ ∀ w, ∃ (c : tm.Cfg) (s : ℕ),
      (s : ℝ) ≤ t w.length ∧ RelatesInSteps tm.TransitionRelation (tm.initCfg w) c s ∧
        c.state = none := by
  constructor
  · intro h w
    obtain ⟨c, ⟨s, hs, hrun⟩, hc⟩ := h w
    exact ⟨c, s, (Nat.le_floor_iff (NNReal.coe_nonneg _)).mp hs, hrun, hc⟩
  · intro h w
    obtain ⟨c, s, hs, hrun, hc⟩ := h w
    exact ⟨c, ⟨s, (Nat.le_floor_iff (NNReal.coe_nonneg _)).mpr hs, hrun⟩, hc⟩

/-- **Single-tape verification for a class of bounds.** A machine is a yes-instance for the
class `F` if there is one bound in `F` that bounds its running time on every input. This is a
predicate on machines, not on an encoding of CSLib single-tape machines. -/
def TimeBoundedByClass (tm : SingleTapeTM Symbol) (F : Set (ℕ → ℝ≥0)) : Prop :=
  ∃ t ∈ F, tm.TimeBoundedByReal t

end Cslib.Turing.SingleTapeTM

namespace Cslib.Turing.MultiTapeTM

variable {k : ℕ} {Symbol State : Type*}

/-- **Real multi-tape time bound.** A deterministic CSLib multi-tape machine satisfies a fixed
nonnegative real time bound `t` if it is time bounded by the pointwise natural floor of `t`.
No assumption is made on the halting output or on the regularity of `t`. -/
def TimeBoundedByReal (tm : Turing.MultiTapeTM k Symbol State) (t : ℕ → ℝ≥0) : Prop :=
  TimeBoundedBy tm fun n ↦ ⌊(t n : ℝ)⌋₊

/-- Flooring does not change a real multi-tape time bound: on every input the first halting step
is at most the floored budget exactly when it is at most the original budget. -/
theorem timeBoundedByReal_iff (tm : Turing.MultiTapeTM k Symbol State) (t : ℕ → ℝ≥0) :
    TimeBoundedByReal tm t ↔ ∀ w, ∃ s : ℕ, (s : ℝ) ≤ t w.length ∧
      tm.HaltsAt (tm.initCfg w) s := by
  constructor
  · intro h w
    obtain ⟨s, hs, hhalt⟩ := _root_.Turing.MultiTapeTM.exists_haltsAt
      (runsInTime_iff_halted.mp (h w))
    exact ⟨s, (Nat.le_floor_iff (NNReal.coe_nonneg _)).mp hs, hhalt⟩
  · intro h w
    obtain ⟨s, hs, hhalt⟩ := h w
    exact runsInTime_iff_halted.mpr <|
      halted_runFrom_mono ((Nat.le_floor_iff (NNReal.coe_nonneg _)).mpr hs) hhalt.halted

namespace Code

/-- **Fixed-bound multi-tape verification.** A finite binary table with `k` work tapes is a
yes-instance for `t` if its decoded machine halts on every input within the specified
length-dependent budget, regardless of its output. -/
def TimeBoundedBy (c : Code k) (t : ℕ → ℝ≥0) : Prop := TimeBoundedByReal c.toTM t

/-- **Multi-tape verification for a class of bounds.** A finite binary table with `k` work tapes
is a yes-instance for `F` if there is one bound in `F` that bounds the decoded machine's running
time on every input. -/
def TimeBoundedByClass (c : Code k) (F : Set (ℕ → ℝ≥0)) : Prop :=
  ∃ t ∈ F, c.TimeBoundedBy t

/-- A binary multi-tape code satisfies a fixed time bound exactly when the clocked evaluator
returns some result on each input with the floored clock for that input's length. This is still
an all-inputs predicate: the evaluator checks only one input at a time. -/
theorem timeBoundedBy_iff_evalSteps (c : Code k) (t : ℕ → ℝ≥0) :
    c.TimeBoundedBy t ↔ ∀ w, (c.evalSteps w ⌊(t w.length : ℝ)⌋₊).isSome :=
  forall_congr' fun w ↦ (c.isSome_evalSteps_iff_runsInTime w _).symm

end Code
end Cslib.Turing.MultiTapeTM
