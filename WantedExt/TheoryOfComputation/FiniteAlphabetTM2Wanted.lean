/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Computability.TuringMachine.Computable

@[expose] public section

namespace WantedExt.TheoryOfComputation.FiniteAlphabetTM2Wanted

/-- **Finite-alphabet TM2 with binary input and output.** For types `α` and `β`, encoders
`e_in : α → List Bool` and `e_out : β → List Bool`, and a function `F : α → β`, the defined
type is exactly `{M : Turing.TM2ComputableInPolyTime e_in e_out F //
∀ k : M.tm.K, Finite (M.tm.Γ k)}`.

Each member carries finitely many stacks, labels and internal states, a finite alphabet for
every stack, designated input and output stacks, a main label, an initial internal state,
and a finite `Turing.TM2.Stmt` tree at each label. The tree supports state-dependent push,
peek and pop of an optional head, state update and branching, ending in a jump or halt.
Popping an empty stack leaves it empty. One `Turing.TM2.step` executes the entire selected
branch; a configuration with absent label has no outgoing step.

The member specifies bijections from the input and output alphabets to `Bool`. For every
`x : α`, it starts at the main label and initial state with `e_in x` mapped through the
inverse input bijection, in list order, on the input stack and all other stacks empty.
It reaches the absent-label configuration with exactly `e_out (F x)` mapped through the
inverse output bijection on the output stack, all other stacks empty, and its internal
state reset to the initial state. The bound is its single polynomial over `ℕ`, evaluated
at `(e_in x).length`, including any seed or framing encoded there. The exact output bits
are required at halt; no subsequent output computation or change of bit model is included.
Neither encoder is required to be injective, and the designated stacks may coincide.

The all-stack finiteness condition refines Mathlib's bundle, which requires finiteness only
for the input alphabet. The wanted datum is the type with this defining equality.

Sources: [Mathlib's bundled TM2 and polynomial-time computation]
(https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/TuringMachine/Computable.lean#L46-L174)
and [TM2 statement trees and steps]
(https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/TuringMachine/StackTuringMachine.lean#L125-L173). -/
public def_wanted finiteAlphabetTM2ComputableInPolyTime {α β : Type}
    (e_in : α → List Bool) (e_out : β → List Bool) (F : α → β) :
    {S : Type 1 // S =
      {M : Turing.TM2ComputableInPolyTime e_in e_out F //
        ∀ k : M.tm.K, Finite (M.tm.Γ k)}}

end WantedExt.TheoryOfComputation.FiniteAlphabetTM2Wanted
