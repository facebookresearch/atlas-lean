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
# Tilings of intermediate-code trees

A finite catalog covers a well-sorted tree by choosing a matching tile and
covering each of its holes in order. Every operand is an expression, even
when the root is a statement. The code of the hole tilings precedes the code
of the root tile, and costs add. Greedy tiling requires a root match of
maximal priority before considering whether the holes can be tiled. A
primitive tile for each ranked operator suffices for completeness on
well-sorted trees in unrestricted mode.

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

/-- **Tilings of intermediate-code trees.** For a finite set `catalog` of tile identifiers,
a tile description `tile` for each identifier, and a Boolean `returnsValue` for each ranked
operator of `L`, `Tiles catalog tile returnsValue greedy addr tree result code cost` is the
inductively generated translation relation below.

Choose a catalog tile whose operator pattern matches the closed tree `tree`. The whole tree
must be well sorted: each operand, including any operand covered by the root tile, must be a
well-sorted expression. A statement may occur only at the root. Tile the holes in left-to-right
order and in the same mode. A value-producing root has result temporary `some addr`; a
statement root has `none`. Hole number `i`, starting at zero, is tiled at `addr ++ [i]` and
must return that temporary. These paths name generated temporaries: distinct tiles in one
derivation have distinct paths. The relation does not model input-program names.

Concatenate the hole code in order, then append the root tile's instruction template instantiated
at the optional root result and the ordered hole temporaries. The cost is the sum of the hole
costs plus the root tile's natural-number cost. With no holes, the prefix code is empty and its
cost is zero. With an empty catalog there is no tiling. In unrestricted mode (`greedy = false`),
a catalog is complete for a compiler if every well-sorted tree it produces admits a tiling.
In greedy mode (`greedy = true`), the root tile must have maximal priority over *all* matching
catalog entries, even those with untileable holes. Ties are allowed; priority may encode size
or a user-supplied order. This relation does not assert ISA correctness.

Source: Andrew C. Myers, *Instruction Selection*, Cornell University CS 4120 (2022), “Mapping
instructions to tiles”, “Tiles as translations”, “Greedy tiling”, and “Optimal tiling”. -/
inductive Tiles (catalog : Finset Id) (tile : Id → Tile L Instr)
    (returnsValue : ∀ {n}, L.Functions n → Bool) (greedy : Bool) :
    List Nat → L.Term Empty → Option (List Nat) → List Instr → Nat → Prop
  /-- **Tiling by a root match.** Use a catalog tile matching a well-sorted tree, subject to
  maximal matching priority in greedy mode. Every hole tiling must return its own address
  as a temporary. Append the root tile's instantiated instructions to the ordered hole code,
  add its cost to the hole costs, and return the root address only for a value-producing
  operator. -/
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
      (children : ∀ i, Tiles catalog tile (@returnsValue) greedy (addr ++ [i.val]) (holes.get i)
        (some (addr ++ [i.val])) (codes i) (costs i)) :
      Tiles catalog tile (@returnsValue) greedy addr tree
        (if returnsValue op then some addr else none)
        ((List.ofFn codes).flatten ++ emit (if returnsValue op then some addr else none)
          (List.ofFn fun i : Fin holes.length ↦ addr ++ [i.val]))
        ((List.ofFn costs).sum + cost)

/-- **Completeness from primitive tiles.** Suppose that for every ranked operator of `L` the
finite catalog contains a tile whose pattern is just that operator with one hole per operand.
Then every well-sorted tree of sort `value` has an unrestricted tiling from any starting address
`addr`. Its result is `some addr` for an expression (`value = true`) and `none` for a statement.
In particular, the catalog is complete for any compiler that produces only well-sorted trees. -/
theorem Tiles.of_primitive_tiles {catalog : Finset Id} {tile : Id → Tile L Instr}
    {returnsValue : ∀ {n}, L.Functions n → Bool}
    (primitive : ∀ {n} (op : L.Functions n), ∃ id ∈ catalog, ∃ priority cost emit,
      tile id = .mk op (fun _ ↦ .var ()) priority cost emit)
    {tree : L.Term Empty} {value : Bool} (sorted : WellSorted returnsValue tree value)
    (addr : List Nat) :
    ∃ code cost, Tiles catalog tile returnsValue false addr tree
      (if value then some addr else none) code cost := by
  induction sorted generalizing addr with
  | @func n op ts operandsSorted ih =>
    obtain ⟨id, hmem, _, _, _, hentry⟩ := primitive op
    have hm : Matches L (.func op (fun _ ↦ .var ())) (.func op ts) (List.ofFn ts) := by
      have h := Matches.func op (fun i ↦ [ts i]) (fun i ↦ Matches.hole (ts i))
      rw [List.ofFn_comp' ts (fun t ↦ [t]), ← List.flatMap_def, List.flatMap_singleton'] at h
      exact h
    have hchild (i : Fin (List.ofFn ts).length) : ∃ code cost,
        Tiles catalog tile returnsValue false (addr ++ [i.val]) ((List.ofFn ts).get i)
          (some (addr ++ [i.val])) code cost := by
      rw [List.get_ofFn]
      exact ih _ _
    choose codes costs htiles using hchild
    exact ⟨_, _, Tiles.cover hmem hentry hm (.func op operandsSorted) (by simp) codes costs htiles⟩

end Cslib.InstructionSelection
