/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.InstructionSelection.TileSyntax
public import Mathlib.Data.Finset.Basic

import Mathlib.Tactic.Choose

/-!
# Structural tilings of intermediate-code trees

This is the tree-covering and code-assembly part of instruction selection,
independent of the meaning of target instructions. In greedy mode, maximal
priority is tested over root matches before tiling any of their holes.

## References

* Andrew C. Myers, *Instruction Selection*, Cornell University CS 4120 lecture
  notes (2022), “Mapping instructions to tiles”, “Tiles as translations”,
  “Greedy tiling”, and the additive cost model in “Optimal tiling”,
  <https://courses.cs.cornell.edu/courses/cs4120/2022sp/notes/tiles/index.html>.
-/

public section

namespace Cslib.InstructionSelection

open FirstOrder

variable {L : Language} {Id Instr : Type*}

/-- **Structural tiling.** `StructuralTiles catalog tile returnsValue greedy addr tree result
code cost` inductively chooses a member of the finite catalog matching the root of a well-sorted
closed tree. Its operands, including those covered by the root tile, must be expressions.
Hole number `i` is covered in the same mode at address `addr ++ [i]` with that address as its
result temporary. The whole tiling returns `some addr` for an expression root and `none` for a
statement root. The code concatenates the hole code left to right, then the template instantiated
at the matched tree, optional root result and ordered hole addresses. The cost adds the fixed
natural-number cost of each tile used, counted once per use. With no holes, the prefix code is
empty and its cost is zero. With an empty catalog there is no tiling. If `greedy = true`, the
root tile has maximal priority over all matching catalog entries (ties allowed), before testing
whether its holes can be tiled. No semantic claim about the templates is made by this relation. -/
inductive StructuralTiles (catalog : Finset Id) (tile : Id → Tile L Instr)
    (returnsValue : ∀ {n}, L.Functions n → Bool) (greedy : Bool) :
    List Nat → L.Term Empty → Option (List Nat) → List Instr → Nat → Prop
  /-- **Structural covering by a root match.** Choose a matching catalog entry on a well-sorted
  tree, subject to the greedy priority condition. Concatenate the hole code before the
  instantiated template and add the chosen tile's fixed cost to the sum of the hole costs. -/
  | cover {id : Id} {n : Nat} {op : L.Functions n} {args : Fin n → L.Term Empty}
      {holes : List (L.Term Empty)} {addr : List Nat}
      (mem : id ∈ catalog)
      (matched : Matches (tile id).pattern (.func op args) holes)
      (sorted : WellSorted returnsValue (.func op args) (returnsValue op))
      (highest : greedy = true → ∀ other ∈ catalog, ∀ hs,
        Matches (tile other).pattern (.func op args) hs →
        (tile other).priority ≤ (tile id).priority)
      (codes : Fin holes.length → List Instr) (costs : Fin holes.length → Nat)
      (children : ∀ i, StructuralTiles catalog tile (@returnsValue) greedy
        (addr ++ [i.val]) (holes.get i) (some (addr ++ [i.val])) (codes i) (costs i)) :
      StructuralTiles catalog tile (@returnsValue) greedy addr (.func op args)
        (if returnsValue op then some addr else none)
        ((List.ofFn codes).flatten ++ (tile id).emit (.func op args)
          (if returnsValue op then some addr else none)
          (List.ofFn fun i : Fin holes.length ↦ addr ++ [i.val]))
        ((List.ofFn costs).sum + (tile id).cost)

/-- **Structural completeness from schematic primitive tiles.** Suppose each ranked operator
is accepted by a catalog entry whose pattern puts a hole at every immediate operand. The same
entry can serve arbitrarily many operators of its arity. Every well-sorted tree of sort `value`
then has an unrestricted structural tiling from any starting address `addr`. Its result is
`some addr` for an expression and `none` for a statement. -/
theorem StructuralTiles.exists_of_primitive_tiles {catalog : Finset Id} {tile : Id → Tile L Instr}
    {returnsValue : ∀ {n}, L.Functions n → Bool}
    (primitive : ∀ {n} (op : L.Functions n), ∃ id ∈ catalog, ∃ accepts : L.Functions n → Prop,
      accepts op ∧ (tile id).pattern = .func accepts (fun _ ↦ .hole))
    {tree : L.Term Empty} {value : Bool} (sorted : WellSorted returnsValue tree value)
    (addr : List Nat) :
    ∃ code cost, StructuralTiles catalog tile returnsValue false addr tree
      (if value then some addr else none) code cost := by
  induction sorted generalizing addr with
  | @func n op ts operandsSorted ih =>
    obtain ⟨id, hmem, _, accepted, hpattern⟩ := primitive op
    have hm : Matches (tile id).pattern (.func op ts) (List.ofFn ts) := by
      rw [hpattern]
      have h := Matches.func accepted (fun i ↦ [ts i]) (fun i ↦ Matches.hole (ts i))
      rwa [List.ofFn_comp' ts (fun t ↦ [t]), ← List.flatMap_def, List.flatMap_singleton'] at h
    have hchild (i : Fin (List.ofFn ts).length) : ∃ code cost,
        StructuralTiles catalog tile returnsValue false (addr ++ [i.val]) ((List.ofFn ts).get i)
          (some (addr ++ [i.val])) code cost := by
      rw [List.get_ofFn]
      exact ih _ _
    choose codes costs htiles using hchild
    exact ⟨_, _, .cover hmem hm (.func op operandsSorted) (by simp) codes costs htiles⟩

end Cslib.InstructionSelection
