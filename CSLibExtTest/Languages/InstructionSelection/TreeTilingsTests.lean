/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.InstructionSelection.TreeTilings
import Mathlib.Tactic.FinCases

/-! # Regression tests for schematic instruction-selection tiles -/

namespace Cslib.InstructionSelection

open FirstOrder

private inductive Op : Nat → Type
  | input (value : Nat) : Op 0
  | mul : Op 2
  | add : Op 2
  | write : Op 1

private def ir : Language := ⟨Op, fun _ ↦ Empty⟩

private def returnsValue : ∀ {n}, ir.Functions n → Bool
  | _, .write => false
  | _, _ => true

private inductive Instr where
  | load (value : Nat) (dst : Option (List Nat))
  | mul (dst : Option (List Nat)) (src : List (List Nat))
  | add (dst : Option (List Nat)) (src : List (List Nat))
  | fused (dst : Option (List Nat)) (src : List (List Nat))
  | write (src : List (List Nat))

private inductive Id where
  | literal
  | mul
  | add
  | fused
  | write
  deriving DecidableEq

private def literalClass : ir.Functions 0 → Prop := fun _ ↦ True
private def addClass : ir.Functions 2 → Prop := fun op ↦ op = Op.add
private def mulClass : ir.Functions 2 → Prop := fun op ↦ op = Op.mul
private def writeClass : ir.Functions 1 → Prop := fun op ↦ op = Op.write

private def fusedOperands : Fin 2 → Pattern ir :=
  ![.func mulClass (fun _ ↦ .hole), .hole]

private def literalValue (t : ir.Term Empty) : Nat :=
  match t with
  | .func (.input v) _ => v
  | _ => 0

private def tile : Id → Tile ir Instr
  | .literal => ⟨0, literalClass, Fin.elim0, 1, 1, fun t dst _ ↦ [.load (literalValue t) dst]⟩
  | .mul => ⟨2, mulClass, fun _ ↦ .hole, 1, 2, fun _ dst src ↦ [.mul dst src]⟩
  | .add => ⟨2, addClass, fun _ ↦ .hole, 1, 3, fun _ dst src ↦ [.add dst src]⟩
  | .fused => ⟨2, addClass, fusedOperands, 2, 9, fun _ dst src ↦ [.fused dst src]⟩
  | .write => ⟨1, writeClass, fun _ ↦ .hole, 1, 4, fun _ _ src ↦ [.write src]⟩

private def catalog : Finset Id := {.literal, .mul, .add, .fused, .write}
private def primitiveCatalog : Finset Id := {.literal, .mul, .add, .write}

private def input (v : Nat) : ir.Term Empty := .func (Op.input v) Fin.elim0
private def product : ir.Term Empty := .func Op.mul ![input 0, input 1]
private def tree : ir.Term Empty := .func Op.add ![product, input 2]
private def writeTree : ir.Term Empty := .func Op.write ![input 0]
private def statementOperand : ir.Term Empty := .func Op.add ![writeTree, input 2]

private theorem input_sorted (v : Nat) : WellSorted returnsValue (input v) true :=
  WellSorted.func (L := ir) (Op.input v) (fun i ↦ i.elim0)

private theorem binary_sorted {op : ir.Functions 2} (hv : returnsValue op = true)
    {a b : ir.Term Empty} (ha : WellSorted returnsValue a true) (hb : WellSorted returnsValue b true) :
    WellSorted returnsValue (.func op ![a, b]) true := by
  rw [← hv]
  refine WellSorted.func op ?_
  intro i
  fin_cases i
  · exact ha
  · exact hb

private theorem product_sorted : WellSorted returnsValue product true :=
  binary_sorted (op := Op.mul) rfl (input_sorted 0) (input_sorted 1)

private theorem tree_sorted : WellSorted returnsValue tree true :=
  binary_sorted (op := Op.add) rfl product_sorted (input_sorted 2)

private theorem write_sorted : WellSorted returnsValue writeTree false :=
  WellSorted.func (L := ir) Op.write (by
    intro i
    fin_cases i
    exact input_sorted 0)

private theorem literal_match (v : Nat) : Matches (tile .literal).pattern (input v) [] := by
  rw [tile, Tile.pattern_mk]
  exact Matches.func (op := Op.input v) (accepts := literalClass) trivial Fin.elim0 (fun i ↦ i.elim0)

private theorem primitive_hole_groups {n : Nat} {xs : Fin n → ir.Term Empty}
    {groups : Fin n → List (ir.Term Empty)}
    (children : ∀ i, Matches .hole (xs i) (groups i)) : groups = fun i ↦ [xs i] := by
  funext i
  have hh := children i
  generalize groups i = hs at hh
  cases hh
  rfl

private theorem binary_match {p : ir.Functions 2 → Prop} {op : ir.Functions 2} (accepted : p op)
    (a b : ir.Term Empty) : Matches (.func p (fun _ ↦ .hole)) (.func op ![a, b]) [a, b] :=
  Matches.func accepted ![[a], [b] ] (by
    intro i
    fin_cases i
    · exact Matches.hole a
    · exact Matches.hole b)

private theorem product_match : Matches (tile .mul).pattern product [input 0, input 1] := by
  rw [tile, Tile.pattern_mk]
  exact binary_match (p := mulClass) (op := Op.mul) rfl (input 0) (input 1)

private theorem add_match (a b : ir.Term Empty) :
    Matches (tile .add).pattern (.func Op.add ![a, b]) [a, b] := by
  rw [tile, Tile.pattern_mk]
  exact binary_match (p := addClass) (op := Op.add) rfl a b

-- The fused pattern cuts two holes under MUL and then the right operand of ADD.
private theorem fused_match : Matches (tile .fused).pattern tree [input 0, input 1, input 2] := by
  rw [tile, Tile.pattern_mk]
  refine Matches.func (accepts := addClass) (op := Op.add) (ps := fusedOperands)
    (ts := ![product, input 2]) rfl ![[input 0, input 1], [input 2] ] ?_
  intro i
  fin_cases i
  · have hm := product_match
    rw [tile, Tile.pattern_mk] at hm
    exact hm
  · exact Matches.hole (input 2)

private theorem write_match : Matches (tile .write).pattern writeTree [input 0] := by
  rw [tile, Tile.pattern_mk]
  refine Matches.func (accepts := writeClass) (op := Op.write) (ps := fun _ ↦ .hole)
    (ts := ![input 0]) rfl ![[input 0] ] ?_
  intro i
  fin_cases i
  exact Matches.hole (input 0)

private theorem input_cover {entries : Finset Id} {greedy : Bool} (mem : Id.literal ∈ entries)
    (v : Nat) (addr : List Nat)
    (highest : greedy = true → ∀ other ∈ entries, ∀ hs,
      Matches (tile other).pattern (input v) hs → (tile other).priority ≤ (tile .literal).priority) :
    StructuralTiles entries tile returnsValue greedy addr (input v) (some addr)
      [.load v (some addr)] 1 := by
  have h := StructuralTiles.cover (tile := tile) (addr := addr) mem (literal_match v)
    (input_sorted v) highest Fin.elim0 Fin.elim0 (fun i ↦ i.elim0)
  simp only [tile, Tile.emit_mk, Tile.cost_mk] at h
  simpa [input, returnsValue, literalValue] using h

private theorem input_unrestricted (v : Nat) (addr : List Nat) :
    StructuralTiles catalog tile returnsValue false addr (input v) (some addr)
      [.load v (some addr)] 1 :=
  input_cover (by decide) v addr (by simp)

private theorem input_greedy (v : Nat) (addr : List Nat) :
    StructuralTiles catalog tile returnsValue true addr (input v) (some addr)
      [.load v (some addr)] 1 :=
  input_cover (by decide) v addr (by
    intro _ other _ _ hmatch
    cases other <;> simp only [tile, Tile.priority_mk] <;> try decide
    rw [tile, Tile.pattern_mk] at hmatch
    cases hmatch)

private theorem product_unrestricted :
    StructuralTiles catalog tile returnsValue false [0] product (some [0])
      [.load 0 (some [0, 0]), .load 1 (some [0, 1]), .mul (some [0]) [ [0, 0], [0, 1] ] ] 4 := by
  have h := StructuralTiles.cover (catalog := catalog) (tile := tile) (greedy := false)
    (addr := [0]) (id := .mul) (by decide) product_match product_sorted (by simp)
    ![[.load 0 (some [0, 0])], [.load 1 (some [0, 1])] ] ![1, 1] (by
      intro i
      fin_cases i
      · exact input_unrestricted 0 [0, 0]
      · exact input_unrestricted 1 [0, 1])
  simp only [tile, Tile.emit_mk, Tile.cost_mk] at h
  exact h

-- The three loads cost 1 each, MUL costs 2 and ADD costs 3.
private theorem tree_unrestricted :
    StructuralTiles catalog tile returnsValue false [] tree (some [])
    [.load 0 (some [0, 0]), .load 1 (some [0, 1]), .mul (some [0]) [ [0, 0], [0, 1] ],
      .load 2 (some [1]), .add (some []) [ [0], [1] ] ] 8 := by
  have h := StructuralTiles.cover (catalog := catalog) (tile := tile) (greedy := false)
    (addr := []) (id := .add) (by decide) (add_match product (input 2)) tree_sorted (by simp)
    ![[.load 0 (some [0, 0]), .load 1 (some [0, 1]), .mul (some [0]) [ [0, 0], [0, 1] ] ],
      [.load 2 (some [1])] ] ![4, 1] (by
      intro i
      fin_cases i
      · exact product_unrestricted
      · exact input_unrestricted 2 [1])
  simp only [tile, Tile.emit_mk, Tile.cost_mk] at h
  exact h

-- The root recurrence selects a matching tile whose optimal-hole cost is at most eight.
example : ∃ (id : Id) (holes : List (ir.Term Empty)) (costs : Fin holes.length → Nat),
    id ∈ catalog ∧ Matches (tile id).pattern tree holes ∧
      (List.ofFn costs).sum + (tile id).cost ≤ 8 := by
  obtain ⟨id, holes, _, costs, mem, matched, _, _, _, leastRoot⟩ :=
    tree_unrestricted.exists_optimal_root
  refine ⟨id, holes, costs, mem, matched, ?_⟩
  apply leastRoot .add (by decide) [product, input 2] (add_match product (input 2))
    ![[.load 0 (some [0, 0]), .load 1 (some [0, 1]),
        .mul (some [0]) [ [0, 0], [0, 1] ] ], [.load 2 (some [1])] ] ![4, 1]
  intro i
  fin_cases i
  · exact product_unrestricted
  · exact input_unrestricted 2 [1]

-- Greedy chooses the wider tile with priority 2; the same tree now costs 3 + 9 = 12.
example : StructuralTiles catalog tile returnsValue true [] tree (some [])
    [.load 0 (some [0]), .load 1 (some [1]), .load 2 (some [2]),
      .fused (some []) [ [0], [1], [2] ] ] 12 := by
  have h := StructuralTiles.cover (catalog := catalog) (tile := tile) (greedy := true)
    (addr := []) (id := .fused) (by decide) fused_match tree_sorted (by
      intro _ other _ _ _
      cases other <;> simp only [tile, Tile.priority_mk] <;> decide)
    ![[.load 0 (some [0])], [.load 1 (some [1])], [.load 2 (some [2])] ] ![1, 1, 1] (by
      intro i
      fin_cases i
      · exact input_greedy 0 [0]
      · exact input_greedy 1 [1]
      · exact input_greedy 2 [2])
  simp only [tile, Tile.emit_mk, Tile.cost_mk] at h
  exact h

example {result : Option (List Nat)} {code : List Instr} :
    ¬ StructuralTiles catalog tile returnsValue true [] tree result code 8 := by
  intro h
  generalize hc : (8 : Nat) = c at h
  cases h
  rename_i id _ _ _ costs _ _ _ highest
  have hp := highest rfl Id.fused (by decide) _ fused_match
  cases id <;> simp only [tile, Tile.priority_mk] at hp <;>
    try exact (by decide : ¬ 2 ≤ 1) hp
  simp only [tile, Tile.cost_mk] at hc
  have hle : 9 ≤ (List.ofFn costs).sum + 9 := Nat.le_add_left _ _
  exact (by decide : ¬ 9 ≤ 8) (hc.symm ▸ hle)

-- A matching expression pattern may not take a statement operand.
example : Matches (tile .add).pattern statementOperand [writeTree, input 2] :=
  add_match writeTree (input 2)

private theorem statement_operand_not_sorted {value : Bool} :
    ¬ WellSorted returnsValue statementOperand value := by
  intro h
  cases h
  rename_i children
  have hw : WellSorted returnsValue writeTree true := children (0 : Fin 2)
  cases hw

example {greedy : Bool} {addr : List Nat} {result : Option (List Nat)} {code : List Instr}
    {cost : Nat} :
    ¬ StructuralTiles catalog tile returnsValue greedy addr statementOperand result code cost := by
  intro h
  cases h
  exact statement_operand_not_sorted (by assumption)

-- Keeping only the ADD class leaves the infinite literal class uncovered.
example {result : Option (List Nat)} {code : List Instr} {cost : Nat} :
    ¬ StructuralTiles ({.add} : Finset Id) tile returnsValue false [] (input 42) result code cost := by
  intro h
  cases h
  rename_i id holes mem codes costs children hm sorted highest
  rw [Finset.mem_singleton] at mem
  subst id
  rw [tile, Tile.pattern_mk] at hm
  cases hm

private def opValue : ∀ {n}, Op n → (Fin n → Nat) → Nat
  | _, .input v, _ => v
  | _, .mul, xs => xs 0 * xs 1
  | _, .add, xs => xs 0 + xs 1
  | _, .write, _ => 0

private noncomputable def testValue (t : ir.Term Empty) (_ : Nat) : Nat :=
  Language.Term.rec (motive := fun _ ↦ Nat) (fun e ↦ nomatch e)
    (fun op _ xs ↦ opValue op xs) t

private noncomputable def testEffect : ir.Term Empty → Nat → Nat
  | .func (.write) args, s => testValue (args 0) s
  | _, s => s

private def putTemp (cfg : Nat × (List Nat → Nat)) (dst : List Nat) (v : Nat) :
    Nat × (List Nat → Nat) := (cfg.1, fun t ↦ if t = dst then v else cfg.2 t)

private def testStep (cfg : Nat × (List Nat → Nat)) : Instr → Nat × (List Nat → Nat)
  | .load v (some dst) => putTemp cfg dst v
  | .add (some dst) (a :: b :: _) => putTemp cfg dst (cfg.2 a + cfg.2 b)
  | .mul (some dst) (a :: b :: _) => putTemp cfg dst (cfg.2 a * cfg.2 b)
  | .write (a :: _) => (cfg.2 a, cfg.2)
  | _ => cfg

private theorem outside_ne {addr t : List Nat} (h : ¬ addr <+: t) : t ≠ addr :=
  fun heq ↦ h (heq ▸ List.prefix_rfl)

private theorem load_valid : Tile.Valid returnsValue testValue testEffect testStep (tile .literal) := by
  apply Tile.Valid.intro
  intro n op args holes hm _ addr s reg _
  rw [tile, Tile.pattern_mk] at hm
  cases hm
  rename_i actual _ _ _ _ _ _
  change Op 0 at actual
  cases actual
  simp [tile, Tile.emit_mk, returnsValue, literalValue, testStep, putTemp, testValue, opValue]
  intro t h
  simp [outside_ne h]

private theorem binary_valid {id : Id} (which : id = .mul ∨ id = .add) :
    Tile.Valid returnsValue testValue testEffect testStep (tile id) := by
  rcases which with rfl | rfl <;>
    apply Tile.Valid.intro <;>
    intro n op args holes hm _ addr s reg ready <;>
    rw [tile, Tile.pattern_mk] at hm <;>
    cases hm
  all_goals
    rename_i actual xs groups accepted children _
    first | change actual = Op.mul at accepted | change actual = Op.add at accepted
    subst actual
    have heq := primitive_hole_groups children
    subst groups
    have h0 : reg (addr ++ [0]) = testValue (xs 0) s := ready ⟨0, Nat.zero_lt_succ 1⟩
    have h1 : reg (addr ++ [1]) = testValue (xs 1) s := ready ⟨1, Nat.lt_succ_self 1⟩
    simp [tile, Tile.emit_mk, returnsValue, testStep, putTemp, testValue, opValue, h0, h1]
    intro t h
    simp [outside_ne h]

private theorem write_valid : Tile.Valid returnsValue testValue testEffect testStep (tile .write) := by
  apply Tile.Valid.intro
  intro n op args holes hm _ addr s reg ready
  rw [tile, Tile.pattern_mk] at hm
  cases hm
  rename_i actual xs groups accepted children _
  change actual = Op.write at accepted
  subst actual
  have heq := primitive_hole_groups children
  subst groups
  have h0 : reg (addr ++ [0]) = testValue (xs 0) s := ready ⟨0, Nat.zero_lt_succ 0⟩
  simp [tile, Tile.emit_mk, returnsValue, testStep, testEffect, h0]

private theorem primitive_valid (id : Id) (mem : id ∈ primitiveCatalog) :
    Tile.Valid returnsValue testValue testEffect testStep (tile id) := by
  cases id
  · exact load_valid
  · exact binary_valid (Or.inl rfl)
  · exact binary_valid (Or.inr rfl)
  · exact False.elim ((by decide : Id.fused ∉ primitiveCatalog) mem)
  · exact write_valid

-- One literal tile emits the exact immediate at every v and charges the same cost each time.
example (v : Nat) : Tiles ({.literal} : Finset Id) tile returnsValue testValue testEffect testStep
    false [] (input v) (some []) [.load v (some [])] 1 := by
  refine Tiles.intro ?_ (input_cover (by decide) v [] (by simp))
  intro id mem
  rw [Finset.mem_singleton] at mem
  subst id
  exact load_valid

-- A finite catalog of primitive classes is complete for this infinite alphabet.
example {t : ir.Term Empty} {value : Bool} (sorted : WellSorted returnsValue t value) :
    ∃ code cost, Tiles primitiveCatalog tile returnsValue testValue testEffect testStep false
      [] t (if value then some [] else none) code cost := by
  refine Tiles.exists_of_primitive_tiles primitive_valid ?_ sorted []
  intro n op
  change Op n at op
  cases op
  · refine ⟨.literal, by decide, literalClass, trivial, ?_⟩
    rw [tile, Tile.pattern_mk]
    congr 1
    funext i
    exact i.elim0
  · exact ⟨.mul, by decide, mulClass, rfl, by rw [tile, Tile.pattern_mk]⟩
  · exact ⟨.add, by decide, addClass, rfl, by rw [tile, Tile.pattern_mk]⟩
  · exact ⟨.write, by decide, writeClass, rfl, by rw [tile, Tile.pattern_mk]⟩

-- Semantic addition needs both siblings' values. The second load must preserve the first.
private theorem addition_tiling :
    Tiles primitiveCatalog tile returnsValue testValue testEffect testStep false []
    (.func Op.add ![input 4, input 9]) (some [])
    [.load 4 (some [0]), .load 9 (some [1]), .add (some []) [ [0], [1] ] ] 5 := by
  apply Tiles.intro primitive_valid
  have h := StructuralTiles.cover (tile := tile) (catalog := primitiveCatalog) (greedy := false)
    (id := .add) (addr := []) (by decide) (add_match (input 4) (input 9))
    (binary_sorted (op := Op.add) rfl (input_sorted 4) (input_sorted 9)) (by simp)
    ![[.load 4 (some [0])], [.load 9 (some [1])] ] ![1, 1] (by
      intro i
      fin_cases i
      · exact input_cover (by decide) 4 [0] (by simp)
      · exact input_cover (by decide) 9 [1] (by simp))
  simp only [tile, Tile.emit_mk, Tile.cost_mk] at h
  exact h

-- Semantic validity is preserved when choosing a least-cost structural cover.
example : ∃ optimalCode optimalCost,
    Tiles primitiveCatalog tile returnsValue testValue testEffect testStep false []
      (.func Op.add ![input 4, input 9]) (some []) optimalCode optimalCost ∧ optimalCost ≤ 5 := by
  obtain ⟨optimalCode, optimalCost, optimal, least⟩ := addition_tiling.exists_optimal
  exact ⟨optimalCode, optimalCost, optimal, least _ _ addition_tiling⟩

example :
    let out := [Instr.load 4 (some [0]), .load 9 (some [1]), .add (some []) [ [0], [1] ] ]
      |>.foldl testStep (7, fun _ ↦ 99)
    (out.1, out.2 [], out.2 [0], out.2 [1], out.2 [6]) = (7, 13, 4, 9, 99) := rfl

-- WRITE reads the supplied hole temporary, updates the output cell, and returns no temporary.
example : Tiles primitiveCatalog tile returnsValue testValue testEffect testStep false [] writeTree
    none [.load 0 (some [0]), .write [ [0] ] ] 5 := by
  apply Tiles.intro primitive_valid
  have h := StructuralTiles.cover (tile := tile) (catalog := primitiveCatalog) (greedy := false)
    (id := .write) (addr := []) (by decide) write_match write_sorted (by simp)
    ![[.load 0 (some [0])] ] ![1] (by
      intro i
      fin_cases i
      exact input_cover (by decide) 0 [0] (by simp))
  simp only [tile, Tile.emit_mk, Tile.cost_mk] at h
  exact h

example : ([Instr.load 0 (some [0]), .write [ [0] ] ].foldl testStep (7, fun _ ↦ 5)).1 = 0 := rfl

private def emptyTile (_ : Unit) : Tile ir Instr :=
  ⟨0, literalClass, Fin.elim0, 1, 1, fun _ _ _ ↦ []⟩

private theorem empty_match : Matches (emptyTile ()).pattern (input 1) [] := by
  rw [emptyTile, Tile.pattern_mk]
  simpa only [tile, Tile.pattern_mk] using literal_match 1

-- The empty template has a structural cover but cannot write the value 1 into a zero register.
example : StructuralTiles ({()} : Finset Unit) emptyTile returnsValue false [] (input 1)
    (some []) [] 1 := by
  have h := StructuralTiles.cover (tile := emptyTile) (catalog := {()}) (greedy := false)
    (id := ()) (addr := []) (by decide) empty_match (input_sorted 1) (by simp)
    Fin.elim0 Fin.elim0 (fun i ↦ i.elim0)
  simpa [input, returnsValue, emptyTile, Tile.emit_mk, Tile.cost_mk] using h

example {result : Option (List Nat)} {code : List Instr} {cost : Nat} :
    ¬ Tiles ({()} : Finset Unit) emptyTile returnsValue testValue testEffect testStep false
      [] (input 1) result code cost := by
  intro tiled
  cases tiled with
  | intro valid _ =>
    have hv := valid () (by decide)
    cases hv with
    | intro correct =>
      have hr := correct empty_match (input_sorted 1) [] 0 (fun _ ↦ 0) (fun i ↦ i.elim0)
      rw [emptyTile, Tile.emit_mk] at hr
      exact Nat.zero_ne_one hr.1.2

end Cslib.InstructionSelection
