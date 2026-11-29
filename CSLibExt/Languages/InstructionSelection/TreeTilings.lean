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

A finite catalog covers a tree by choosing a matching tile and covering each
of its holes in order. The code of the hole tilings precedes the code of the
root tile, and costs add. Greedy tiling requires a root match of maximal
priority before considering whether the holes can be tiled. A primitive tile
for each ranked operator suffices for completeness in unrestricted mode.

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

Choose a catalog tile whose operator pattern matches the closed tree `tree`. Recursively tile
each subtree left by a hole, in left-to-right order and in the same mode. A value-producing
root has result temporary `some addr`; a statement root has `none`. Hole number `i`, starting
at zero, uses `addr ++ [i]` as the base for its own tiling. These paths name generated temporaries:
distinct tiles in one derivation have distinct paths. A statement hole contributes code and cost
but no temporary. The relation does not model input-program names or their representation.

Concatenate the hole code in order, then append the root tile's instruction template instantiated
at the root result and the ordered hole results. The cost is the sum of the hole costs plus the
root tile's natural-number cost. With no holes, the prefix code is empty and its cost is zero.
With an empty catalog there is no tiling. In unrestricted mode (`greedy = false`), a catalog is
complete for a compiler if every tree it produces admits some result, code, and cost. In greedy
mode (`greedy = true`), the root tile must have maximal priority over *all* matching catalog
entries, even those with untileable holes. Ties are allowed; priority may encode size or a
user-supplied order. This is a syntactic translation relation, not a claim of ISA correctness.

Source: Andrew C. Myers, *Instruction Selection*, Cornell University CS 4120 (2022), “Mapping
instructions to tiles”, “Tiles as translations”, “Greedy tiling”, and “Optimal tiling”. -/
inductive Tiles (catalog : Finset Id) (tile : Id → Tile L Instr)
    (returnsValue : ∀ {n}, L.Functions n → Bool) (greedy : Bool) :
    List Nat → L.Term Empty → Option (List Nat) → List Instr → Nat → Prop
  /-- **Tiling by a root match.** Use a catalog tile matching the root with ordered holes,
  subject to maximal matching priority in greedy mode. Append its instantiated instructions to
  the ordered hole code, add its cost to the hole costs, and return the root temporary only for
  a value-producing operator. -/
  | cover {id : Id} {tree : L.Term Empty} {holes : List (L.Term Empty)} {addr : List Nat}
      {arity : Nat} {op : L.Functions arity} {operands : Fin arity → L.Term Unit}
      {priority cost : Nat} {emit : Option (List Nat) → List (Option (List Nat)) → List Instr}
      (mem : id ∈ catalog) (entry : tile id = .mk op operands priority cost emit)
      (matched : Matches L (.func op operands) tree holes)
      (highest : greedy = true → ∀ {other : Id} {a : Nat} {f : L.Functions a}
        {ps : Fin a → L.Term Unit} {p c : Nat}
        {e : Option (List Nat) → List (Option (List Nat)) → List Instr} {hs : List (L.Term Empty)},
        other ∈ catalog → tile other = .mk f ps p c e → Matches L (.func f ps) tree hs →
        p ≤ priority)
      (results : Fin holes.length → Option (List Nat))
      (codes : Fin holes.length → List Instr) (costs : Fin holes.length → Nat)
      (children : ∀ i, Tiles catalog tile (@returnsValue) greedy (addr ++ [i.val]) (holes.get i)
        (results i) (codes i) (costs i)) :
      Tiles catalog tile (@returnsValue) greedy addr tree
        (if returnsValue op then some addr else none)
        ((List.ofFn codes).flatten ++
          emit (if returnsValue op then some addr else none) (List.ofFn results))
        ((List.ofFn costs).sum + cost)

/-- **Completeness from primitive tiles.** Suppose that for every ranked operator of `L` the
finite catalog contains a tile whose pattern is just that operator with one hole per operand.
Then every closed tree has an unrestricted tiling, from any starting address and for any choice
of value-producing operators. In particular, the catalog is complete for any compiler producing
such trees. -/
theorem Tiles.of_primitive_tiles {catalog : Finset Id} {tile : Id → Tile L Instr}
    {returnsValue : ∀ {n}, L.Functions n → Bool}
    (primitive : ∀ {n} (op : L.Functions n), ∃ id ∈ catalog, ∃ priority cost emit,
      tile id = .mk op (fun _ ↦ .var ()) priority cost emit)
    (tree : L.Term Empty) (addr : List Nat) :
    ∃ result code cost, Tiles catalog tile returnsValue false addr tree result code cost := by
  induction tree generalizing addr with
  | var e => nomatch e
  | func op ts ih =>
    obtain ⟨id, hmem, _, _, _, hentry⟩ := primitive op
    have hm : Matches L (.func op (fun _ ↦ .var ())) (.func op ts) (List.ofFn ts) := by
      have h := Matches.func op (fun i ↦ [ts i]) (fun i ↦ Matches.hole (ts i))
      rw [List.ofFn_comp' ts (fun t ↦ [t]), ← List.flatMap_def, List.flatMap_singleton'] at h
      exact h
    have hchild (i : Fin (List.ofFn ts).length) : ∃ result code cost,
        Tiles catalog tile returnsValue false (addr ++ [i.val]) ((List.ofFn ts).get i)
          result code cost := by
      rw [List.get_ofFn]
      exact ih _ _
    choose results codes costs htiles using hchild
    exact ⟨_, _, _, Tiles.cover hmem hentry hm (by simp) results codes costs htiles⟩

end Cslib.InstructionSelection
