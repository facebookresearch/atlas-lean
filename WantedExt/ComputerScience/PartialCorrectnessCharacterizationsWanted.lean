/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.IMP.Denotational
public import CSLibExt.Languages.IMP.Hoare
public import Mathlib.Basic.Rel

@[expose] public section

namespace Cslib.IMP

/-- **Strongest postcondition of an IMP command.** The relational image of `P` under
`Denote c`, containing exactly the terminating final states reachable from `P`. -/
def sp (c : Cmd) (P : Assertion) : Assertion :=
  fun final => final ∈
    SetRel.image {pair : State × State | Denote c pair.1 pair.2} {state | P state}

/-- Forward and backward characterizations of partial correctness:
`sp c P` entails `Q` iff `{P} c {Q}` is valid, which holds iff `P` entails `wlp c Q`.
Moreover, `sp c P` is itself a valid postcondition and entails every valid postcondition
for `P` and `c`. Entailment is inclusion of the corresponding sets of states.
By `Denote.iff_bigStep`, the image concerns terminating final states, not intermediate
configurations of a diverging run. Neither validity nor `wlp` asserts termination.

Source: Frank Pfenning, *Weakest Preconditions and Strongest Postconditions*,
CMU 15-414, lecture 11 (2022), §§2–3 and 5–6. -/
theorem_wanted valid_iff_sp_wlp (c : Cmd) (P Q : Assertion) :
    ((sp c P).Entails Q ↔ Valid P c Q) ∧
      (Valid P c Q ↔ P.Entails (wlp c Q)) ∧
      Valid P c (sp c P) ∧
      (∀ Q' : Assertion, Valid P c Q' → (sp c P).Entails Q')

end Cslib.IMP

end
