/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.DenseSAT
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Card

/-!
# Counting satisfying assignments of dense CNF formulas

The shared vocabulary of the proof that the permanent is `#P`-complete: the number of
satisfying assignments of a dense CNF formula over a fixed number of variables.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete

open Cslib.Complexity.DenseSAT

/-- **Number of satisfying assignments of a dense CNF formula.** For a natural number $V$ and a
dense CNF formula $\varphi$, this is the number of assignments $a : \{0, \dots, V - 1\} \to
\{\mathrm{true}, \mathrm{false}\}$ such that the list $(a_0, \dots, a_{V-1})$ satisfies every
clause of $\varphi$. -/
noncomputable def satCount (V : ℕ) (φ : CNF) : ℕ :=
  Set.ncard {a : Fin V → Bool | cnfSat φ (List.ofFn a)}

/-- **Number of literal slots of a dense CNF formula.** The total, over all clauses of $\varphi$,
of the number of slots that hold a literal. -/
def numLits (φ : CNF) : ℕ :=
  (φ.map fun c => c.countP Option.isSome).sum

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete
