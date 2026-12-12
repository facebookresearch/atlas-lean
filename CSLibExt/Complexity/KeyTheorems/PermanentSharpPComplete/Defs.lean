/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.DenseSAT
public import MathlibExt.Computability.BinaryNatEncoding
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Perm

/-!
# Shared definitions of the proof that the permanent is #P-complete

`permValue` is the function of the statement, under a name the parts of the proof can use before
the statement's module; `numLits φ` is the number of literal slots of a dense CNF formula.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete

open Cslib.Complexity.DenseSAT

/- The permanent of an encoded 0-1 matrix, `0` on every other bitstring: the body of `permFun`
in the statement, verbatim, so that `permFun = permValue` holds by definition. -/
noncomputable def permValue (x : List Bool) : ℕ :=
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := ℕ × List ℕ) x with
  | some (n, entries) =>
    if entries.length = n * n ∧ ∀ e ∈ entries, e ≤ 1 then
      (Finset.univ : Finset (Equiv.Perm (Fin n))).sum (fun σ =>
        (Finset.univ : Finset (Fin n)).prod
          (fun i => entries.getD (i.val * n + (σ i).val) 0))
    else 0
  | none => 0

/-- **Number of literal slots of a dense CNF formula.** For a dense CNF formula $\varphi$, the
sum over its clauses of the number of slots that hold a literal. -/
def numLits (φ : CNF) : ℕ :=
  (φ.map fun c => c.countP Option.isSome).sum

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete
