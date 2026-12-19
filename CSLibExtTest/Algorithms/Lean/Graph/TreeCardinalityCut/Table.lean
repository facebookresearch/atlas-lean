/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.TreeCardinalityCut.Table
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.Ring.Int
meta import CSLibExt.Algorithms.Lean.Graph.TreeCardinalityCut.Table

/-! A cheaper one-vertex choice depends on whether the attachment vertex must be kept. -/

namespace Cslib.Algorithms.Lean.TreeCardinalityCut.TableTests

open Finset Piece

private def arm : Piece ℕ := (atom 0).join ((atom 1).join (atom 2))
private def w (e : Sym2 ℕ) : ℤ := if e = s(0, 1) then 4 else -1

private theorem valid : arm.Valid := by simp [arm,Piece.Valid,Piece.vertices]

example {z} (h : z ∈ table w arm) (rootSide : arm.root ∉ z.2) (k : z.2.card = 1) :
    z.1 ≤ -1 := by
  have s : ({2} : Finset ℕ) ⊆ arm.vertices := by decide
  have bit : arm.root ∈ ({2} : Finset ℕ) ↔ arm.root ∈ z.2 := iff_of_false (by decide) rootSide
  have le := table_entry_le w arm valid h {2} s (by simp [k]) bit
  exact le.trans_eq (by decide)

private def check : IO Unit := do
  let xs := table w arm
  let outside := xs.filter (fun z => z.2.card == 1 && 0 ∉ z.2)
  let inside := xs.filter (fun z => z.2.card == 1 && 0 ∈ z.2)
  unless outside == [(-1,{2})] && inside == [(4,{0})] do
    throw (IO.userError "retain both conditional optima: -1 without root, 4 with root")
  unless select xs 0 == some (0,∅) && select xs 3 == some (0,{0,1,2}) && (select xs 4).isNone do
    throw (IO.userError "empty/full boundary and missing cardinality")

  -- Without disjoint child labels even the stored cost need not price the returned set.
  let bad := (Piece.atom (0 : ℕ)).join (.atom 0)
  let neg := fun _ : Sym2 ℕ => (-3 : ℤ)
  unless select (table neg bad) 1 == some (-3, {0}) && boundary neg bad.edges {0} == 0 do
    throw (IO.userError "repeated vertex charged as if the copies were on different sides")

  -- A linear order alone does not justify discarding larger partial costs. Addition
  -- on Fin 3 wraps: for this valid four-vertex star the stored size-two cost is 1,
  -- whereas the competing side {0,1} cuts spokes of weights 1 and 2, totaling 0.
  let tree := (((Piece.atom (0 : ℕ)).join (.atom 1)).join (.atom 2)).join (.atom 3)
  let wt := fun e : Sym2 ℕ => if e = s(0, 1) then (0 : Fin 3) else if e = s(0, 2) then 1 else 2
  unless (select (table wt tree) 2).map Prod.fst == some 1 && boundary wt tree.edges {0,1} == 0 do
    throw (IO.userError "modular cost order is not preserved by addition")

#eval check

end Cslib.Algorithms.Lean.TreeCardinalityCut.TableTests
