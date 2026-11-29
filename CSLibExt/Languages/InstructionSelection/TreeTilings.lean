/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.InstructionSelection.StructuralTilings

/-!
# Tilings of intermediate-code trees

A tiling combines a structural cover of a well-sorted intermediate-code tree
with a finite catalog of semantically valid tiles. Validity is relative to an
abstract IR evaluator and target instruction semantics, not a concrete ISA.

## References

* Andrew C. Myers, *Instruction Selection*, Cornell University CS 4120 lecture
  notes (2022), “Mapping instructions to tiles”, “Tiles as translations”,
  “Greedy tiling”, and the additive cost model in “Optimal tiling”,
  <https://courses.cs.cornell.edu/courses/cs4120/2022sp/notes/tiles/index.html>.
-/

public section

namespace Cslib.InstructionSelection

open FirstOrder

variable {L : Language} {Id Instr State Value : Type*}

/-- **Tilings of intermediate-code trees.** For a finite catalog of tile identifiers and their
tile descriptions, `Tiles` requires a structural cover and semantic validity of every catalog
entry. The Boolean `returnsValue` classifies the IR operators. Every operand of the input tree
must be a well-sorted expression; a statement may occur only at the root. Recursively tile the
root match's holes in the same mode, give hole number `i` the fresh temporary `addr ++ [i]`, and
emit their code left to right before the instantiated root template. The result is `some addr`
for an expression root and `none` for a statement root. Costs add as natural numbers. With no
holes the prefix code and cost are empty and zero; an empty catalog has no tiling.

Validity is relative to the total IR expression evaluator `eval`, IR statement transformer
`effect`, and instruction step `step` on the source state and temporary store. At every
well-sorted match, whenever the hole temporaries contain the respective expression values in the
initial state, the template must either preserve the source state and compute the expression's
value into its result temporary, or perform the statement's state transformation with no result.
Temporaries outside the tile's address prefix must be preserved. This can describe control effects
via the state, but does not fix a target ISA.

In greedy mode (`greedy = true`), the root tile must have maximal priority among all matching
catalog entries before attempting to tile the holes; ties are allowed. In unrestricted mode
(`greedy = false`) no priority comparison is required. The catalog is complete for a compiler
if each well-sorted tree it produces admits an unrestricted tiling.

Source: Andrew C. Myers, *Instruction Selection*, Cornell University CS 4120 (2022), “Mapping
instructions to tiles”, “Tiles as translations”, “Greedy tiling”, and “Optimal tiling”. -/
inductive Tiles (catalog : Finset Id) (tile : Id → Tile L Instr)
    (returnsValue : ∀ {n}, L.Functions n → Bool)
    (eval : L.Term Empty → State → Value) (effect : L.Term Empty → State → State)
    (step : State × (List Nat → Value) → Instr → State × (List Nat → Value)) (greedy : Bool) :
    List Nat → L.Term Empty → Option (List Nat) → List Instr → Nat → Prop
  /-- **Tiling with a valid catalog.** A structural cover is a tiling if every entry in the
  catalog satisfies the template's value or effect specification and temporary frame condition. -/
  | intro {addr tree result code cost}
      (valid : ∀ id ∈ catalog, Tile.Valid returnsValue eval effect step (tile id))
      (cover : StructuralTiles catalog tile returnsValue greedy addr tree result code cost) :
      Tiles catalog tile returnsValue eval effect step greedy addr tree result code cost

/-- **Completeness from valid primitive tiles.** Suppose every member of the finite catalog is
valid for the supplied IR and instruction semantics and there is a primitive tile for every
ranked operator, with one hole per operand. Every well-sorted tree then has an unrestricted
tiling from any starting address `addr`: its result is `some addr` for an expression and `none`
for a statement. -/
theorem Tiles.of_primitive_tiles {catalog : Finset Id} {tile : Id → Tile L Instr}
    {returnsValue : ∀ {n}, L.Functions n → Bool}
    {eval : L.Term Empty → State → Value} {effect : L.Term Empty → State → State}
    {step : State × (List Nat → Value) → Instr → State × (List Nat → Value)}
    (valid : ∀ id ∈ catalog, Tile.Valid returnsValue eval effect step (tile id))
    (primitive : ∀ {n} (op : L.Functions n), ∃ id ∈ catalog, ∃ priority cost emit,
      tile id = .mk op (fun _ ↦ .var ()) priority cost emit)
    {tree : L.Term Empty} {value : Bool} (sorted : WellSorted returnsValue tree value)
    (addr : List Nat) :
    ∃ code cost, Tiles catalog tile returnsValue eval effect step false addr tree
      (if value then some addr else none) code cost := by
  obtain ⟨code, cost, cover⟩ := StructuralTiles.of_primitive_tiles primitive sorted addr
  exact ⟨code, cost, .intro valid cover⟩

end Cslib.InstructionSelection
