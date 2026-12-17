/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.InstructionSelection.TileSyntax
public import Mathlib.Data.Finset.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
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

/-- **Least-cost structural tiling.** If a finite catalog admits an unrestricted structural tiling
of a well-sorted intermediate-code tree, then it admits one whose additive natural-number cost is
at most that of every other unrestricted structural tiling of the same tree.

Source: Andrew C. Myers, *Instruction Selection*, Cornell University CS 4120 (2022), “Optimal
tiling”, <https://courses.cs.cornell.edu/courses/cs4120/2022sp/notes/tiles/index.html>. -/
theorem StructuralTiles.exists_optimal {catalog : Finset Id} {tile : Id → Tile L Instr}
    {returnsValue : ∀ {n}, L.Functions n → Bool} {addr : List Nat} {tree : L.Term Empty}
    {result : Option (List Nat)} {code : List Instr} {cost : Nat}
    (tiled : StructuralTiles catalog tile returnsValue false addr tree result code cost) :
    ∃ optimalCode optimalCost,
      StructuralTiles catalog tile returnsValue false addr tree result optimalCode optimalCost ∧
      ∀ otherCode otherCost,
        StructuralTiles catalog tile returnsValue false addr tree result otherCode otherCost →
          optimalCost ≤ otherCost := by
  classical
  let HasCost : Nat → Prop := fun candidate ↦
    ∃ candidateCode, StructuralTiles catalog tile returnsValue false addr tree result
      candidateCode candidate
  have existsCost : ∃ candidate, HasCost candidate := ⟨cost, code, tiled⟩
  obtain ⟨optimalCode, optimal⟩ := Nat.find_spec existsCost
  refine ⟨optimalCode, Nat.find existsCost, optimal, ?_⟩
  intro otherCode otherCost other
  exact Nat.find_min' existsCost ⟨otherCode, other⟩

/-- Every hole tiling used by a globally least-cost root cover is itself least-cost for that hole.
Replacing one child by a cheaper tiling would otherwise decrease the additive root cost.

Source: Andrew C. Myers, *Instruction Selection*, Cornell University CS 4120 (2022), “Optimal
tiling”, <https://courses.cs.cornell.edu/courses/cs4120/2022sp/notes/tiles/index.html>. -/
theorem StructuralTiles.child_cost_le_of_optimal_cover
    {catalog : Finset Id} {tile : Id → Tile L Instr}
    {returnsValue : ∀ {k}, L.Functions k → Bool}
    {id : Id} {n : Nat} {op : L.Functions n} {args : Fin n → L.Term Empty}
    {holes : List (L.Term Empty)} {addr : List Nat}
    (mem : id ∈ catalog) (matched : Matches (tile id).pattern (.func op args) holes)
    (sorted : WellSorted returnsValue (.func op args) (returnsValue op))
    (codes : Fin holes.length → List Instr) (costs : Fin holes.length → Nat)
    (children : ∀ i, StructuralTiles catalog tile returnsValue false
      (addr ++ [i.val]) (holes.get i) (some (addr ++ [i.val])) (codes i) (costs i))
    (optimal : ∀ otherCode otherCost,
      StructuralTiles catalog tile returnsValue false addr (.func op args)
        (if returnsValue op then some addr else none) otherCode otherCost →
        (List.ofFn costs).sum + (tile id).cost ≤ otherCost)
    (i : Fin holes.length) {otherCode : List Instr} {otherCost : Nat}
    (other : StructuralTiles catalog tile returnsValue false (addr ++ [i.val]) (holes.get i)
      (some (addr ++ [i.val])) otherCode otherCost) :
    costs i ≤ otherCost := by
  classical
  by_contra not_le
  have lower : otherCost < costs i := Nat.lt_of_not_ge not_le
  let replacementCodes := Function.update codes i otherCode
  let replacementCosts := Function.update costs i otherCost
  have replacementChildren : ∀ j, StructuralTiles catalog tile returnsValue false
      (addr ++ [j.val]) (holes.get j) (some (addr ++ [j.val]))
        (replacementCodes j) (replacementCosts j) := by
    intro j
    by_cases hji : j = i
    · subst j
      simpa [replacementCodes, replacementCosts] using other
    · simpa [replacementCodes, replacementCosts, Function.update, hji] using children j
  have replaced := StructuralTiles.cover (greedy := false) mem matched sorted (by simp)
    replacementCodes replacementCosts replacementChildren
  have old_le_new := optimal _ _ replaced
  have new_lt_old : (List.ofFn replacementCosts).sum < (List.ofFn costs).sum := by
    rw [List.sum_ofFn, List.sum_ofFn]
    apply Finset.sum_lt_sum
    · intro j _
      by_cases hji : j = i
      · subst j
        simpa [replacementCosts] using Nat.le_of_lt lower
      · simp [replacementCosts, hji]
    · refine ⟨i, Finset.mem_univ _, ?_⟩
      simpa [replacementCosts] using lower
  exact (Nat.not_lt_of_ge old_le_new) (Nat.add_lt_add_right new_lt_old (tile id).cost)

/-- **Optimal root recurrence for structural tilings.** Every tileable tree has a root tile whose
holes have least-cost tilings. Their additive cost—the root tile's cost plus the sum of those hole
costs—is no larger than the cost of any unrestricted structural tiling of the whole tree, and no
larger than the corresponding sum for any other matching root tile with tileable holes.

Source: Andrew C. Myers, *Instruction Selection*, Cornell University CS 4120 (2022), “Optimal
tiling”, <https://courses.cs.cornell.edu/courses/cs4120/2022sp/notes/tiles/index.html>. -/
theorem StructuralTiles.exists_optimal_root
    {catalog : Finset Id} {tile : Id → Tile L Instr}
    {returnsValue : ∀ {k}, L.Functions k → Bool}
    {n : Nat} {op : L.Functions n} {args : Fin n → L.Term Empty} {addr : List Nat}
    {code : List Instr} {cost : Nat}
    (tiled : StructuralTiles catalog tile returnsValue false addr (.func op args)
      (if returnsValue op then some addr else none) code cost) :
    ∃ (id : Id) (holes : List (L.Term Empty))
      (codes : Fin holes.length → List Instr) (costs : Fin holes.length → Nat),
      id ∈ catalog ∧
      Matches (tile id).pattern (.func op args) holes ∧
      WellSorted returnsValue (.func op args) (returnsValue op) ∧
      (∀ i, StructuralTiles catalog tile returnsValue false
          (addr ++ [i.val]) (holes.get i) (some (addr ++ [i.val])) (codes i) (costs i) ∧
        ∀ otherCode otherCost,
          StructuralTiles catalog tile returnsValue false
            (addr ++ [i.val]) (holes.get i) (some (addr ++ [i.val])) otherCode otherCost →
            costs i ≤ otherCost) ∧
      (∀ otherCode otherCost,
        StructuralTiles catalog tile returnsValue false addr (.func op args)
          (if returnsValue op then some addr else none) otherCode otherCost →
          (List.ofFn costs).sum + (tile id).cost ≤ otherCost) ∧
      ∀ otherId ∈ catalog, ∀ (otherHoles : List (L.Term Empty)),
        Matches (tile otherId).pattern (.func op args) otherHoles →
        ∀ (otherCodes : Fin otherHoles.length → List Instr)
          (otherCosts : Fin otherHoles.length → Nat),
          (∀ i, StructuralTiles catalog tile returnsValue false
            (addr ++ [i.val]) (otherHoles.get i) (some (addr ++ [i.val]))
              (otherCodes i) (otherCosts i)) →
          (List.ofFn costs).sum + (tile id).cost ≤
            (List.ofFn otherCosts).sum + (tile otherId).cost := by
  obtain ⟨optimalCode, optimalCost, optimal, least⟩ := tiled.exists_optimal
  cases optimal with
  | @cover id _ _ _ holes _ mem matched sorted _ codes costs children =>
      refine ⟨id, holes, codes, costs, mem, matched, sorted, ?_, least, ?_⟩
      · intro i
        refine ⟨children i, ?_⟩
        intro otherCode otherCost other
        exact child_cost_le_of_optimal_cover mem matched sorted codes costs children least i other
      · intro otherId otherMem otherHoles otherMatched otherCodes otherCosts otherChildren
        exact least _ _ (.cover otherMem otherMatched sorted (by simp)
          otherCodes otherCosts otherChildren)

end Cslib.InstructionSelection
