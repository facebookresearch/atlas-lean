/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.BinReg.Defs
public import CSLibExt.Computability.Complexity.BinReg.Compile.Bits

/-!
# Flattening binary register programs

A structured binary register program is laid out as a list of instructions with numeric jump
targets: a primitive statement becomes one instruction that applies its operation and goes to a
successor address, a branch condition becomes one instruction that jumps to one of two
addresses. `Placed G s a e` says that the instructions `G` contain `s` laid out at addresses
`a, …, a + size s - 1` with exit address `e`; `code` builds such a layout.
-/

@[expose] public section

namespace Cslib.Complexity.BinReg.Compile

/-- **Flat instructions.** `prim op i j k next` applies the operation `op` to registers `j` and
`k`, writes the result to register `i` and goes to address `next`; `cond op j k tt ff` evaluates
the condition `op` on registers `j` and `k` and goes to `tt` or `ff`. -/
inductive Ins (R : ℕ)
  | prim (op : Op) (i j k : Fin R) (next : ℕ)
  | cond (op : Op) (j k : Fin R) (tt ff : ℕ)

variable {R : ℕ}

/-- **Operation of an instruction.** -/
def Ins.op : Ins R → Op
  | .prim op .. => op
  | .cond op .. => op

/-- **First operand register of an instruction.** -/
def Ins.j : Ins R → Fin R
  | .prim _ _ j _ _ => j
  | .cond _ j _ _ _ => j

/-- **Second operand register of an instruction.** -/
def Ins.k : Ins R → Fin R
  | .prim _ _ _ k _ => k
  | .cond _ _ k _ _ => k

/-- **Size of a laid-out program.** The number of instructions of a structured program: one per
primitive statement and one per branch or loop condition. -/
def size : Stmt R → ℕ
  | .seq s u => size s + size u
  | .ite _ s u => 1 + size s + size u
  | .loop _ b => 1 + size b
  | _ => 1

/-- **Every program has an instruction.** -/
theorem one_le_size : ∀ s : Stmt R, 1 ≤ size s
  | .seq s u => by have := one_le_size s; simp only [size]; omega
  | .ite _ s u => by simp only [size]; omega
  | .loop _ b => by simp only [size]; omega
  | .zero _ | .inc _ | .copy _ _ | .add _ _ _ | .sub _ _ _ | .dbl _ | .half _ => le_rfl

/-- **Instruction of a branch condition.** `lt i j` compares registers `i` and `j`; `odd i` reads
register `i` (as both operands). -/
def condIns : Cond R → ℕ → ℕ → Ins R
  | .lt i j, tt, ff => .cond .lt i j tt ff
  | .odd i, tt, ff => .cond .odd i i tt ff

/-- **Condition operations.** The operation a condition instruction evaluates, with its value on
the operand values. -/
theorem condIns_eval (c : Cond R) (tt ff : ℕ) (σ : Regs R) :
    ∃ op j k, condIns c tt ff = .cond op j k tt ff ∧
      ∀ a b : List Bool, bv a = σ j → bv b = σ k →
        trun op (start op) (zipO a b) = ([], c.eval σ) := by
  cases c with
  | lt i j =>
      refine ⟨.lt, i, j, rfl, fun a b ha hb => ?_⟩
      change trun .lt (false, false) (zipO a b) = _
      rw [trun_lt, ha, hb]
      simp only [Cond.eval]
      split_ifs with h1 h2 <;> simp_all
  | odd i =>
      refine ⟨.odd, i, i, rfl, fun a b ha _ => ?_⟩
      change trun .odd (false, false) (zipO a b) = _
      rw [trun_odd, ha]
      rfl

/-- **A program laid out in flat code.** `Placed G s a e`: the instructions `G` hold the
structured program `s` at addresses `a` to `a + size s - 1`, with exit address `e`. -/
def Placed (G : ℕ → Option (Ins R)) : Stmt R → ℕ → ℕ → Prop
  | .zero i, a, e => G a = some (.prim .zero i i i e)
  | .inc i, a, e => G a = some (.prim .inc i i i e)
  | .copy i j, a, e => G a = some (.prim .copy i j j e)
  | .add i j k, a, e => G a = some (.prim .add i j k e)
  | .sub i j k, a, e => G a = some (.prim .sub i j k e)
  | .dbl i, a, e => G a = some (.prim .dbl i i i e)
  | .half i, a, e => G a = some (.prim .half i i i e)
  | .seq s u, a, e => Placed G s a (a + size s) ∧ Placed G u (a + size s) e
  | .ite c s u, a, e =>
      G a = some (condIns c (a + 1) (a + 1 + size s)) ∧ Placed G s (a + 1) e ∧
        Placed G u (a + 1 + size s) e
  | .loop c b, a, e => G a = some (condIns c (a + 1) e) ∧ Placed G b (a + 1) a

/-- **Placement reads only its own addresses.** -/
theorem Placed.congr {G G' : ℕ → Option (Ins R)} :
    ∀ {s : Stmt R} {a e : ℕ}, Placed G s a e →
      (∀ pc, a ≤ pc → pc < a + size s → G' pc = G pc) → Placed G' s a e
  | .zero _, a, _, h, hG | .inc _, a, _, h, hG | .copy _ _, a, _, h, hG
  | .add _ _ _, a, _, h, hG | .sub _ _ _, a, _, h, hG | .dbl _, a, _, h, hG
  | .half _, a, _, h, hG => by
      simp only [Placed] at h ⊢
      rw [hG a le_rfl (Nat.lt_add_of_pos_right (one_le_size _))]; exact h
  | .seq s u, a, e, ⟨h1, h2⟩, hG => by
      simp only [size] at hG
      exact ⟨h1.congr fun pc h h' => hG pc h (by omega),
        h2.congr fun pc h h' => hG pc (by omega) (by omega)⟩
  | .ite c s u, a, e, ⟨h0, h1, h2⟩, hG => by
      simp only [size] at hG
      exact ⟨by rw [hG a le_rfl (by omega)]; exact h0,
        h1.congr fun pc h h' => hG pc (by omega) (by omega),
        h2.congr fun pc h h' => hG pc (by omega) (by omega)⟩
  | .loop c b, a, e, ⟨h0, h1⟩, hG => by
      simp only [size] at hG
      exact ⟨by rw [hG a le_rfl (by omega)]; exact h0,
        h1.congr fun pc h h' => hG pc (by omega) (by omega)⟩

/-- **Flat code of a structured program.** The instruction at address `pc` of the layout of `s`
at address `a` with exit address `e`, or `none` outside the layout. -/
def code : Stmt R → ℕ → ℕ → ℕ → Option (Ins R)
  | .zero i, a, e, pc => if pc = a then some (.prim .zero i i i e) else none
  | .inc i, a, e, pc => if pc = a then some (.prim .inc i i i e) else none
  | .copy i j, a, e, pc => if pc = a then some (.prim .copy i j j e) else none
  | .add i j k, a, e, pc => if pc = a then some (.prim .add i j k e) else none
  | .sub i j k, a, e, pc => if pc = a then some (.prim .sub i j k e) else none
  | .dbl i, a, e, pc => if pc = a then some (.prim .dbl i i i e) else none
  | .half i, a, e, pc => if pc = a then some (.prim .half i i i e) else none
  | .seq s u, a, e, pc =>
      if pc < a + size s then code s a (a + size s) pc else code u (a + size s) e pc
  | .ite c s u, a, e, pc =>
      if pc = a then some (condIns c (a + 1) (a + 1 + size s))
      else if pc < a + 1 + size s then code s (a + 1) e pc else code u (a + 1 + size s) e pc
  | .loop c b, a, e, pc => if pc = a then some (condIns c (a + 1) e) else code b (a + 1) a pc

/-- **Flat code is empty outside its layout.** -/
theorem code_eq_none : ∀ (s : Stmt R) (a e pc : ℕ), (pc < a ∨ a + size s ≤ pc) →
    code s a e pc = none
  | .zero _, a, _, pc, h | .inc _, a, _, pc, h | .copy _ _, a, _, pc, h
  | .add _ _ _, a, _, pc, h | .sub _ _ _, a, _, pc, h | .dbl _, a, _, pc, h
  | .half _, a, _, pc, h => by
      simp only [code, size] at h ⊢
      rw [ite_eq_right (by omega)]
  | .seq s u, a, e, pc, h => by
      simp only [code, size] at h ⊢
      split_ifs with h1
      · exact code_eq_none s _ _ _ (by omega)
      · exact code_eq_none u _ _ _ (by omega)
  | .ite c s u, a, e, pc, h => by
      simp only [code, size] at h ⊢
      split_ifs with h0 h1
      · omega
      · exact code_eq_none s _ _ _ (by omega)
      · exact code_eq_none u _ _ _ (by omega)
  | .loop c b, a, e, pc, h => by
      simp only [code, size] at h ⊢
      split_ifs with h0
      · omega
      · exact code_eq_none b _ _ _ (by omega)

/-- **Flat code is a layout.** The flat code of `s` at address `a` with exit `e` holds `s` at
address `a` with exit `e`. -/
theorem placed_code : ∀ (s : Stmt R) (a e : ℕ), Placed (code s a e) s a e
  | .zero _, _, _ | .inc _, _, _ | .copy _ _, _, _ | .add _ _ _, _, _ | .sub _ _ _, _, _
  | .dbl _, _, _ | .half _, _, _ => by simp [Placed, code]
  | .seq s u, a, e => by
      refine ⟨(placed_code s a (a + size s)).congr fun pc h h' => ?_,
        (placed_code u (a + size s) e).congr fun pc h h' => ?_⟩
      · simp only [code]; rw [ite_eq_left h']
      · simp only [code]; rw [ite_eq_right (by omega)]
  | .ite c s u, a, e => by
      refine ⟨by simp [code], (placed_code s (a + 1) e).congr fun pc h h' => ?_,
        (placed_code u (a + 1 + size s) e).congr fun pc h h' => ?_⟩
      · simp only [code]; rw [ite_eq_right (by omega), ite_eq_left h']
      · simp only [code]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  | .loop c b, a, e => by
      refine ⟨by simp [code], (placed_code b (a + 1) a).congr fun pc h h' => ?_⟩
      simp only [code]; rw [ite_eq_right (by omega)]

end Cslib.Complexity.BinReg.Compile
