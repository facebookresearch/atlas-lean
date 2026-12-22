/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.TreeVertexColorSum
meta import CSLibExt.Algorithms.Lean.Graph.TreeVertexColorSum
import Mathlib.Algebra.BigOperators.Fin

/-! An optimal sum coloring can use three labels on a bipartite tree. -/

namespace Cslib.Algorithms.Lean.TreeVertexColorSum.Tests

open SimpleGraph

private abbrev double := fromRel fun u v : Fin 8 =>
  (u = 0 ∧ 1 ≤ v.val ∧ v.val ≤ 4) ∨ (u = 1 ∧ 5 ≤ v.val)

-- A lower bound on arbitrary positive labels, without using the computed minimum.
example (c : double.Coloring ℕ+) : 11 ≤ ∑ v, (c v : ℕ) := by
  let z (v : Fin 8) := (c v : ℕ)
  have ne {x y} (edge : double.Adj x y) : z x ≠ z y := fun eq => c.valid edge (Subtype.ext eq)
  have core := ne (x := 0) (y := 1) (by decide)
  have a := ne (x := 0) (y := 2) (by decide); have b := ne (x := 0) (y := 3) (by decide)
  have d := ne (x := 0) (y := 4) (by decide); have e := ne (x := 1) (y := 5) (by decide)
  have f := ne (x := 1) (y := 6) (by decide); have g := ne (x := 1) (y := 7) (by decide)
  have pos (i) : 0 < z i := (c i).property
  have p0 := pos 0; have p1 := pos 1; have p2 := pos 2; have p3 := pos 3; have p4 := pos 4
  have p5 := pos 5; have p6 := pos 6; have p7 := pos 7
  change 11 ≤ ∑ v, z v; simp only [Fin.sum_univ_succ]
  change 11 ≤ z 0 + (z 1 + (z 2 + (z 3 + (z 4 + (z 5 + (z 6 + z 7))))))
  by_cases h0 : z 0 = 1 <;> by_cases h1 : z 1 = 1 <;> omega

-- For labels one and two, adjacent vertices determine opposite labels. On this tree each
-- bipartition has four vertices, so both choices of the first label give cost twelve.
private def bipartite (swap : Bool) (x : Fin 8) : ℕ :=
  if decide (x = 0 ∨ x.val ≥ 5) == swap then 1 else 2

example : ∀ b : Bool, (∀ x y, double.Adj x y → bipartite b x ≠ bipartite b y) ∧
    ∑ v, bipartite b v = 12 := by decide

private def check : IO Unit := do
  let some (k,v) := solve double (fun _ => 1) 0 | throw (IO.userError "double star rejected")
  unless k == 11 && (v.toList.map PNat.val).eraseDups.length == 3 do
    throw (IO.userError "the three-color optimum beats both bipartition colorings")
  let G := fromRel fun a b : Fin 3 => a = 1 ∧ b ≠ 1
  unless (solve G (fun i => if i = 1 then 5 else 1) 0).map Prod.fst == some 9 &&
      (solve G (fun _ => 1) 0).map Prod.fst == some 4 do throw (IO.userError "vertex weights")
  unless (solve (⊥ : SimpleGraph (Fin 1)) (fun _ => 7) 0).map Prod.fst == some 7 &&
      (solve double (fun _ => 0) 7).map Prod.fst == some 0 do throw (IO.userError "boundary cases")

#eval check

end Cslib.Algorithms.Lean.TreeVertexColorSum.Tests
