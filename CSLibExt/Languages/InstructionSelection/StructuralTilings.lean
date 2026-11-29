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
at the optional root result and ordered hole addresses. The cost adds the natural-number costs of
the hole tilings and root tile; with no holes, the prefix code is empty and its cost is zero.
With an empty catalog there is no tiling. If `greedy = true`, the root tile has maximal priority
over all matching catalog entries (ties allowed), before testing whether the holes can be tiled.
No semantic claim about the templates is made by this relation. -/
inductive StructuralTiles (catalog : Finset Id) (tile : Id → Tile L Instr)
    (returnsValue : ∀ {n}, L.Functions n → Bool) (greedy : Bool) :
    List Nat → L.Term Empty → Option (List Nat) → List Instr → Nat → Prop
  /-- **Structural covering by a root match.** Choose a matching catalog entry on a well-sorted
  tree, subject to the greedy priority condition. Assemble the ordered code and additive cost
  from the covers of the holes and the chosen entry. -/
  | cover {id : Id} {tree : L.Term Empty} {holes : List (L.Term Empty)} {addr : List Nat}
      {arity : Nat} {op : L.Functions arity} {operands : Fin arity → L.Term Unit}
      {priority cost : Nat} {emit : Option (List Nat) → List (List Nat) → List Instr}
      (mem : id ∈ catalog) (entry : tile id = .mk op operands priority cost emit)
      (matched : Matches L (.func op operands) tree holes)
      (sorted : WellSorted returnsValue tree (returnsValue op))
      (highest : greedy = true → ∀ {other : Id} {a : Nat} {f : L.Functions a}
        {ps : Fin a → L.Term Unit} {p c : Nat}
        {e : Option (List Nat) → List (List Nat) → List Instr} {hs : List (L.Term Empty)},
        other ∈ catalog → tile other = .mk f ps p c e → Matches L (.func f ps) tree hs →
        p ≤ priority)
      (codes : Fin holes.length → List Instr) (costs : Fin holes.length → Nat)
      (children : ∀ i, StructuralTiles catalog tile (@returnsValue) greedy
        (addr ++ [i.val]) (holes.get i) (some (addr ++ [i.val])) (codes i) (costs i)) :
      StructuralTiles catalog tile (@returnsValue) greedy addr tree
        (if returnsValue op then some addr else none)
        ((List.ofFn codes).flatten ++ emit (if returnsValue op then some addr else none)
          (List.ofFn fun i : Fin holes.length ↦ addr ++ [i.val]))
        ((List.ofFn costs).sum + cost)

/-- **Structural completeness from primitive tiles.** If the finite catalog contains a tile
for every ranked operator of `L` with exactly one hole per operand, every well-sorted tree of
sort `value` has an unrestricted structural tiling from any starting address `addr`. The result
is `some addr` for an expression (`value = true`) and `none` for a statement. -/
theorem StructuralTiles.of_primitive_tiles {catalog : Finset Id} {tile : Id → Tile L Instr}
    {returnsValue : ∀ {n}, L.Functions n → Bool}
    (primitive : ∀ {n} (op : L.Functions n), ∃ id ∈ catalog, ∃ priority cost emit,
      tile id = .mk op (fun _ ↦ .var ()) priority cost emit)
    {tree : L.Term Empty} {value : Bool} (sorted : WellSorted returnsValue tree value)
    (addr : List Nat) :
    ∃ code cost, StructuralTiles catalog tile returnsValue false addr tree
      (if value then some addr else none) code cost := by
  induction sorted generalizing addr with
  | @func n op ts operandsSorted ih =>
    obtain ⟨id, hmem, _, _, _, hentry⟩ := primitive op
    have hm : Matches L (.func op (fun _ ↦ .var ())) (.func op ts) (List.ofFn ts) := by
      have h := Matches.func op (fun i ↦ [ts i]) (fun i ↦ Matches.hole (ts i))
      rw [List.ofFn_comp' ts (fun t ↦ [t]), ← List.flatMap_def, List.flatMap_singleton'] at h
      exact h
    have hchild (i : Fin (List.ofFn ts).length) : ∃ code cost,
        StructuralTiles catalog tile returnsValue false (addr ++ [i.val]) ((List.ofFn ts).get i)
          (some (addr ++ [i.val])) code cost := by
      rw [List.get_ofFn]
      exact ih _ _
    choose codes costs htiles using hchild
    exact ⟨_, _, .cover hmem hentry hm (.func op operandsSorted) (by simp) codes costs htiles⟩

end Cslib.InstructionSelection
