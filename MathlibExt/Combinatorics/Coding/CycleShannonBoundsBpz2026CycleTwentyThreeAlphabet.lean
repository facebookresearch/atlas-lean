/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`ShannonBounds/BaseC23CosetData.lean` (shannon-capacity-lean,
https://github.com/spectra-research/shannon-capacity-lean, revision
`aa21eeb12b75b0413d3fa9fb4208b5d0bf2c4d65`): the coordinatewise interval expansion.
Copyright (c) 2026 Pjotr Buys, Sven Polak, Jeroen Zuiddam. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Pjotr Buys, Sven Polak, Jeroen Zuiddam
-/

module

public import Mathlib.Data.ZMod.Basic

/-!
# The alphabet expansion from the 21-cycle to the 23-cycle

The projection identifies $0$ and $2$ over $0$, and $1$ and $22$ over $20$. Each other
letter of the 21-cycle has one preimage, obtained by adding two to its representative.

## References

* Pjotr Buys, Sven Polak and Jeroen Zuiddam, accompanying formalization to *Lean-verified
  lower bounds for the Shannon capacity of odd cycles*, arXiv:2607.29681v1 (2026).
  The interval expansion is described in `ShannonBounds/BaseC23CosetData.lean` at
  https://github.com/spectra-research/shannon-capacity-lean/blob/aa21eeb12b75b0413d3fa9fb4208b5d0bf2c4d65/ShannonBounds/BaseC23CosetData.lean.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Coding.CycleGraphCode

/-- **Projection for the BPZ alphabet expansion.** A residue modulo $23$ with representative
$0$ or $2$ maps to $0$ modulo $21$. The representatives $1$ and $22$ map to $20$.
Every other representative maps to itself minus two, modulo $21$. -/
def bpzC23Project (b : ZMod 23) : ZMod 21 :=
  if b = 1 then 20 else (b.val - 2 : ℕ)

/-- **Fibers of the BPZ alphabet projection.** The lifts of $0$ are $0,2$ and the lifts of $20$
are $1,22$. For a residue $a$ other than $0$ and $20$, the only lift is represented
by $a$'s least nonnegative representative plus two. -/
theorem bpzC23Project_eq_iff (a : ZMod 21) (b : ZMod 23) :
    bpzC23Project b = a ↔
      if a = 0 then b = 0 ∨ b = 2
      else if a = 20 then b = 1 ∨ b = 22
      else b = (a.val + 2 : ℕ) := by
  revert a b
  decide +kernel

end MathlibExt.Combinatorics.Coding.CycleGraphCode
