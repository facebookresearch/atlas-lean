/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.InstructionSelection.TreeTilings
import Mathlib.Tactic.FinCases

/-! # Regression tests for instruction-selection tilings -/

namespace Cslib.InstructionSelection

open FirstOrder

private inductive Op : Nat → Type
  | input (value : Fin 3) : Op 0
  | mul : Op 2
  | add : Op 2
  | write : Op 1

private def ir : Language := ⟨Op, fun _ ↦ Empty⟩

private def returnsValue : ∀ {n}, ir.Functions n → Bool
  | _, .write => false
  | _, _ => true

private inductive Instr where
  | load (value : Fin 3) (dst : Option (List Nat))
  | mul (dst : Option (List Nat)) (src : List (List Nat))
  | add (dst : Option (List Nat)) (src : List (List Nat))
  | fused (dst : Option (List Nat)) (src : List (List Nat))
  | write (src : List (List Nat))

private inductive Id where
  | input (value : Fin 3)
  | mul
  | add
  | fused
  | write
  deriving DecidableEq

private def fusedOperands : Fin 2 → ir.Term Unit := ![.func Op.mul (fun _ ↦ .var ()), .var ()]

private def tile : Id → Tile ir Instr
  | .input value => .mk (Op.input value) (fun _ ↦ .var ()) 1 1 (fun dst _ ↦ [.load value dst])
  | .mul => .mk Op.mul (fun _ ↦ .var ()) 1 2 (fun dst src ↦ [.mul dst src])
  | .add => .mk Op.add (fun _ ↦ .var ()) 1 3 (fun dst src ↦ [.add dst src])
  | .fused => .mk Op.add fusedOperands 2 9 (fun dst src ↦ [.fused dst src])
  | .write => .mk Op.write (fun _ ↦ .var ()) 1 4 (fun _ src ↦ [.write src])

private def catalog : Finset Id := {.input 0, .input 1, .input 2, .mul, .add, .fused, .write}

private def input (value : Fin 3) : ir.Term Empty := .func (Op.input value) Fin.elim0
private def product : ir.Term Empty := .func Op.mul ![input 0, input 1]
private def tree : ir.Term Empty := .func Op.add ![product, input 2]
private def writeTree : ir.Term Empty := .func Op.write ![input 0]
private def statementOperand : ir.Term Empty := .func Op.add ![writeTree, input 2]

private theorem input_sorted (v : Fin 3) : WellSorted returnsValue (input v) true :=
  WellSorted.func (L := ir) (Op.input v) (fun i ↦ i.elim0)

private theorem product_sorted : WellSorted returnsValue product true :=
  WellSorted.func (L := ir) Op.mul (by
    intro i
    fin_cases i
    · exact input_sorted 0
    · exact input_sorted 1)

private theorem tree_sorted : WellSorted returnsValue tree true :=
  WellSorted.func (L := ir) Op.add (by
    intro i
    fin_cases i
    · exact product_sorted
    · exact input_sorted 2)

private theorem write_sorted : WellSorted returnsValue writeTree false :=
  WellSorted.func (L := ir) Op.write (by
    intro i
    fin_cases i
    exact input_sorted 0)

private theorem product_match :
    Matches ir (.func Op.mul (fun _ ↦ .var ())) product [input 0, input 1] :=
  Matches.func Op.mul ![[input 0], [input 1] ] (by
    intro i
    fin_cases i
    · exact Matches.hole (input 0)
    · exact Matches.hole (input 1))

private theorem add_match (a b : ir.Term Empty) :
    Matches ir (.func Op.add (fun _ ↦ .var ())) (.func Op.add ![a, b]) [a, b] :=
  Matches.func Op.add ![[a], [b] ] (by
    intro i
    fin_cases i
    · exact Matches.hole a
    · exact Matches.hole b)

-- The fused pattern cuts two holes under MUL and then the right operand of ADD.
private theorem fused_match :
    Matches ir (.func Op.add fusedOperands) tree [input 0, input 1, input 2] :=
  Matches.func Op.add ![[input 0, input 1], [input 2] ] (by
    intro i
    fin_cases i
    · exact product_match
    · exact Matches.hole (input 2))

private theorem input_match (v : Fin 3) :
    Matches ir (.func (Op.input v) (fun _ ↦ .var ())) (input v) [] :=
  Matches.func (L := ir) (Op.input v) Fin.elim0 (fun i ↦ i.elim0)

private theorem input_mem (v : Fin 3) : Id.input v ∈ catalog := by
  fin_cases v <;> decide

private theorem input_unrestricted (v : Fin 3) (addr : List Nat) :
    Tiles catalog tile returnsValue false addr (input v) (some addr) [.load v (some addr)] 1 :=
  Tiles.cover (tile := tile) (input_mem v) rfl (input_match v) (input_sorted v) (by simp)
    Fin.elim0 Fin.elim0 (fun i ↦ i.elim0)

private theorem product_unrestricted :
    Tiles catalog tile returnsValue false [0] product (some [0])
      [.load 0 (some [0, 0]), .load 1 (some [0, 1]), .mul (some [0]) [ [0, 0], [0, 1] ] ] 4 :=
  Tiles.cover (catalog := catalog) (tile := tile) (id := .mul) (by decide) rfl product_match
    product_sorted (by simp) ![[.load 0 (some [0, 0])], [.load 1 (some [0, 1])] ] ![1, 1] (by
      intro i
      fin_cases i
      · exact input_unrestricted 0 [0, 0]
      · exact input_unrestricted 1 [0, 1])

-- Primitive tiling, even though the catalog also admits a larger root match.
-- The three loads cost 1 each, MUL costs 2, and ADD costs 3.
example : Tiles catalog tile returnsValue false [] tree (some [])
    [.load 0 (some [0, 0]), .load 1 (some [0, 1]), .mul (some [0]) [ [0, 0], [0, 1] ],
      .load 2 (some [1]), .add (some []) [ [0], [1] ] ] 8 :=
  Tiles.cover (catalog := catalog) (tile := tile) (id := .add) (by decide) rfl
    (add_match product (input 2)) tree_sorted (by simp)
    ![[.load 0 (some [0, 0]), .load 1 (some [0, 1]), .mul (some [0]) [ [0, 0], [0, 1] ] ],
      [.load 2 (some [1])] ] ![4, 1] (by
      intro i
      fin_cases i
      · exact product_unrestricted
      · exact input_unrestricted 2 [1])

private theorem input_greedy (v : Fin 3) (addr : List Nat) :
    Tiles catalog tile returnsValue true addr (input v) (some addr) [.load v (some addr)] 1 :=
  Tiles.cover (tile := tile) (input_mem v) rfl (input_match v) (input_sorted v) (by
    intro _ other _ _ _ _ _ _ _ _ he hm
    cases other <;> cases he <;> first | exact Nat.le_refl 1 | cases hm)
    Fin.elim0 Fin.elim0 (fun i ↦ i.elim0)

-- Greedy chooses the wider tile with priority 2. Its total cost is 3 + 9 = 12, not 8.
example : Tiles catalog tile returnsValue true [] tree (some [])
    [.load 0 (some [0]), .load 1 (some [1]), .load 2 (some [2]),
      .fused (some []) [ [0], [1], [2] ] ] 12 :=
  Tiles.cover (catalog := catalog) (tile := tile) (id := .fused) (by decide) rfl fused_match
    tree_sorted (by
      intro _ other _ _ _ _ _ _ _ _ he _
      cases other <;> cases he <;> decide)
    ![[.load 0 (some [0])], [.load 1 (some [1])], [.load 2 (some [2])] ] ![1, 1, 1] (by
      intro i
      fin_cases i
      · exact input_greedy 0 [0]
      · exact input_greedy 1 [1]
      · exact input_greedy 2 [2])

-- The primitive cost cannot be achieved greedily: the matching fused tile has higher
-- priority than every other entry, and costs 9 before counting any holes.
example {result : Option (List Nat)} {code : List Instr} :
    ¬ Tiles catalog tile returnsValue true [] tree result code 8 := by
  intro h
  generalize hc : (8 : Nat) = cost at h
  cases h
  rename_i id _ _ _ _ _ _ _ _ he _ costs _ _ _ highest
  have hp := highest rfl (other := Id.fused) (by decide) rfl fused_match
  cases id <;> cases he <;> try exact (by decide : ¬ 2 ≤ 1) hp
  have hle : 9 ≤ (List.ofFn costs).sum + 9 := Nat.le_add_left _ _
  exact (by decide : ¬ 9 ≤ 8) (hc.symm ▸ hle)

-- A statement takes the value from its one hole but returns no temporary.
example : Tiles catalog tile returnsValue false [] writeTree none
    [.load 0 (some [0]), .write [ [0] ] ] 5 := by
  have hm : Matches ir (.func Op.write (fun _ ↦ .var ())) writeTree [input 0] :=
    Matches.func Op.write ![[input 0] ] (by
      intro i
      fin_cases i
      exact Matches.hole (input 0))
  exact Tiles.cover (catalog := catalog) (tile := tile) (id := .write) (by decide) rfl hm
    write_sorted (by simp) ![[.load 0 (some [0])] ] ![1] (by
      intro i
      fin_cases i
      exact input_unrestricted 0 [0])

-- ADD's primitive tile matches structurally, but WRITE cannot supply an expression operand.
example : Matches ir (.func Op.add (fun _ ↦ .var ())) statementOperand [writeTree, input 2] :=
  add_match writeTree (input 2)

private theorem statement_operand_not_sorted {value : Bool} :
    ¬ WellSorted returnsValue statementOperand value := by
  intro h
  cases h
  rename_i hchildren
  have hwrite : WellSorted returnsValue writeTree true := hchildren (0 : Fin 2)
  cases hwrite

example {greedy : Bool} {addr : List Nat} {result : Option (List Nat)} {code : List Instr}
    {cost : Nat} : ¬ Tiles catalog tile returnsValue greedy addr statementOperand result code cost := by
  intro h
  cases h
  exact statement_operand_not_sorted (by assumption)

-- Keeping only ADD supplies no match for a nullary input and is not complete.
example {result : Option (List Nat)} {code : List Instr} {cost : Nat} :
    ¬ Tiles ({.add} : Finset Id) tile returnsValue false [] (input 0) result code cost := by
  intro h
  cases h
  rename_i id _ _ _ _ _ _ _ mem he _ _ _ hm _ _
  rw [Finset.mem_singleton] at mem
  subst id
  cases he
  cases hm

-- Client of the completeness theorem: every operator in this small IR has its one-node tile.
example {t : ir.Term Empty} {value : Bool} (sorted : WellSorted returnsValue t value) :
    ∃ code cost, Tiles catalog tile returnsValue false [] t
      (if value then some [] else none) code cost := by
  refine Tiles.of_primitive_tiles ?_ sorted []
  intro n op
  change Op n at op
  cases op with
  | input v => exact ⟨.input v, input_mem v, _, _, _, rfl⟩
  | mul => exact ⟨.mul, by decide, _, _, _, rfl⟩
  | add => exact ⟨.add, by decide, _, _, _, rfl⟩
  | write => exact ⟨.write, by decide, _, _, _, rfl⟩

end Cslib.InstructionSelection
