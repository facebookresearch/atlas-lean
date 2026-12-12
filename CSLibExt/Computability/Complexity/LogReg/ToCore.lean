/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.LogReg.Basic
public import CSLibExt.Computability.Complexity.LogReg.Core

/-!
# Compiling log-space register programs to the core language

Every program `p : Stmt R` of `LogReg.Basic` is compiled to a core program
`p.toCore : Core.Stmt (R + scratch)` over the `R` user registers followed by `scratch` scratch
registers, and every bounded run of `p` is simulated by a bounded run of `p.toCore` that starts
and ends with the input head on the first input cell and the scratch registers at `0`
(`Cslib.Complexity.LogReg.Exec.toCore`). The proof is on natural numbers only.

## Design

* **Macros.** Each primitive statement and each condition is a short core program built from
  count-down loops: `clear i` decrements `r_i` to `0`, `pour j a` moves `r_j` into `r_a`, and
  `copy j a u` copies `r_j` into `r_a` through `r_u`, restoring `r_j`. Addition, truncated
  subtraction, doubling and halving pour copies of their operands into the target. Reading the
  input moves the head right as many cells as the address says (stopping at the blank after the
  input), reads the symbol and moves back; reading the length moves the head to the end of the
  input and back.
* **Conditions.** A condition is evaluated by a program (`Cond.corePrep`) that leaves a number
  in the first scratch register (`Cond.coreVal`: `r_j ∸ r_i` for `r_i < r_j`, and
  `(r_j ∸ r_i) + (r_i ∸ r_j)` for `r_i = r_j`), followed by a core test of that register
  (`Cond.coreTest`); parity tests the user register directly. The scratch register is cleared at
  the start of each branch, of each loop iteration and after the loop.
* **Register bounds.** Every intermediate value of a macro is at most an operand or the result,
  so it stays below the bound `B` of the user run.
* **Proofs.** The macro lemmas are stated for arbitrary distinct registers of a core register
  file; the side conditions about `Function.update` are closed by case analysis on registers
  (the local tactic `regs`). Loops are handled by one lemma (`ToCore.exec_loop_iter`) that runs
  a loop through an explicit sequence of states.

## Main definitions

* `Cslib.Complexity.LogReg.ToCore.scratch`, `Cslib.Complexity.LogReg.ToCore.extRegs`.
* `Cslib.Complexity.LogReg.Stmt.toCore`: the compiler.

## Main results

* `Cslib.Complexity.LogReg.Exec.toCore`: the simulation theorem.
-/

@[expose] public section

namespace Cslib.Complexity.LogReg

open Function

/-- Closes a goal about values of register files built with `Function.update`, by cases on the
registers involved. -/
local macro "regs" : tactic =>
  `(tactic| ((try simp only [Function.update_apply]) <;> (try split_ifs) <;> subst_vars <;>
    first | rfl | omega | (simp_all; done) | (simp_all <;> omega)))

/-- Closes an equation between register files built with `Function.update`, pointwise. -/
local macro "regs_ext" : tactic => `(tactic| (funext q; regs))

namespace ToCore

variable {k : ℕ} {x : List Bool} {B : ℕ}

/-! ### Derived rules of the core semantics -/

/-- **Rewriting the final registers.** If `Exec x B p h τ h' τ₁` and `τ₁ = τ₂`, then
`Exec x B p h τ h' τ₂`. -/
theorem exec_of_eq {p : Core.Stmt k} {h h' : Fin (x.length + 2)} {τ τ₁ τ₂ : Fin k → ℕ}
    (he : Core.Exec x B p h τ h' τ₁) (e : τ₁ = τ₂) : Core.Exec x B p h τ h' τ₂ := by
  subst e; exact he

/-- **Rewriting the final head and registers.** If `Exec x B p h τ h₁ τ₁`, `h₁ = h₂` and
`τ₁ = τ₂`, then `Exec x B p h τ h₂ τ₂`. -/
theorem exec_of_eq' {p : Core.Stmt k} {h h₁ h₂ : Fin (x.length + 2)} {τ τ₁ τ₂ : Fin k → ℕ}
    (he : Core.Exec x B p h τ h₁ τ₁) (eh : h₁ = h₂) (e : τ₁ = τ₂) :
    Core.Exec x B p h τ h₂ τ₂ := by
  subst eh; subst e; exact he

/-- **Head positions.** `pos x n` is the head position `min n (|x| + 1)`. -/
def pos (x : List Bool) (n : ℕ) : Fin (x.length + 2) := ⟨min n (x.length + 1), by omega⟩

/-- **Value of a head position.** `(pos x n).val = min n (|x| + 1)`. -/
@[simp] theorem pos_val (x : List Bool) (n : ℕ) : (pos x n).val = min n (x.length + 1) := rfl

/-- **Moving right.** If `h + 1 = h'`, then `right` moves the head from `h` to `h'`. -/
theorem exec_right {h h' : Fin (x.length + 2)} {τ : Fin k → ℕ} (hh : h.val + 1 = h'.val) :
    Core.Exec x B .right h τ h' τ := by
  have := h'.isLt
  have e : Turing.moveInputPos h .pos = h' := by
    rw [Turing.moveInputPos_pos_of_ne_right h (by omega)]
    exact Fin.ext (by change h.val + 1 = h'.val; omega)
  subst e; exact .right

/-- **Moving left.** If `h = h' + 1`, then `left` moves the head from `h` to `h'`. -/
theorem exec_left {h h' : Fin (x.length + 2)} {τ : Fin k → ℕ} (hh : h.val = h'.val + 1) :
    Core.Exec x B .left h τ h' τ := by
  have h0 : h ≠ 0 := by
    rintro rfl
    rw [Fin.val_zero] at hh
    omega
  have e : Turing.moveInputPos h .neg = h' := by
    rw [Turing.moveInputPos_neg_of_ne_left h h0]
    exact Fin.ext (by change h.val - 1 = h'.val; omega)
  subst e; exact .left

/-- **A nonzero test.** If `τ i ≠ 0`, then the test `nz i` holds. -/
theorem eval_nz_true {i : Fin k} {h : Fin (x.length + 2)} {τ : Fin k → ℕ} (hi : τ i ≠ 0) :
    (Core.Test.nz i).eval x h τ = true := by
  simp [Core.Test.eval, hi]

/-- **A zero test.** If `τ i = 0`, then the test `nz i` fails. -/
theorem eval_nz_false {i : Fin k} {h : Fin (x.length + 2)} {τ : Fin k → ℕ} (hi : τ i = 0) :
    (Core.Test.nz i).eval x h τ = false := by
  simp [Core.Test.eval, hi]

/-- **The symbol under the head.** If `1 ≤ h`, then `inputAt x h = x[h - 1]?`. -/
theorem inputAt_eq {h : Fin (x.length + 2)} (hh : 1 ≤ h.val) :
    Core.inputAt x h = x[h.val - 1]? := by
  rw [Core.inputAt, ite_eq_right (show h.val ≠ 0 by omega)]

/-- **No blank inside the input.** If `1 ≤ h ≤ |x|`, then the test `inBlank` fails at `h`. -/
theorem eval_inBlank_false {h : Fin (x.length + 2)} {τ : Fin k → ℕ} (h1 : 1 ≤ h.val)
    (h2 : h.val ≤ x.length) : (Core.Test.inBlank : Core.Test k).eval x h τ = false := by
  simp only [Core.Test.eval]
  rw [inputAt_eq h1, List.getElem?_eq_getElem (show h.val - 1 < x.length by omega)]
  rfl

/-- **The blank after the input.** If `|x| < h`, then the test `inBlank` holds at `h`. -/
theorem eval_inBlank_true {h : Fin (x.length + 2)} {τ : Fin k → ℕ} (h2 : x.length < h.val) :
    (Core.Test.inBlank : Core.Test k).eval x h τ = true := by
  simp only [Core.Test.eval]
  rw [inputAt_eq (by omega), List.getElem?_eq_none (show x.length ≤ h.val - 1 by omega)]
  rfl

/-- **Not blank inside the input.** If `1 ≤ h ≤ |x|`, then the test `not inBlank` holds at
`h`. -/
theorem eval_notInBlank_true {h : Fin (x.length + 2)} {τ : Fin k → ℕ} (h1 : 1 ≤ h.val)
    (h2 : h.val ≤ x.length) : (Core.Test.not .inBlank : Core.Test k).eval x h τ = true := by
  simp only [Core.Test.eval] at *
  have := eval_inBlank_false (τ := τ) h1 h2
  simp only [Core.Test.eval] at this
  rw [this]; rfl

/-- **Blank after the input.** If `|x| < h`, then the test `not inBlank` fails at `h`. -/
theorem eval_notInBlank_false {h : Fin (x.length + 2)} {τ : Fin k → ℕ}
    (h2 : x.length < h.val) : (Core.Test.not .inBlank : Core.Test k).eval x h τ = false := by
  have := eval_inBlank_true (τ := τ) h2
  simp only [Core.Test.eval] at this ⊢
  rw [this]; rfl

/-- **Running a loop through a sequence of states.** If for every `n < N` the test `t` holds at
`(H (n + 1), T (n + 1))` and `body` runs from there to `(H n, T n)`, then the loop runs from
`(H N, T N)` to wherever it runs from `(H 0, T 0)`. -/
theorem exec_loop_iter {t : Core.Test k} {body : Core.Stmt k} {h h' : Fin (x.length + 2)}
    {τ τ' : Fin k → ℕ} (H : ℕ → Fin (x.length + 2)) (T : ℕ → Fin k → ℕ) (N : ℕ)
    (step : ∀ n < N, t.eval x (H (n + 1)) (T (n + 1)) = true ∧
      Core.Exec x B body (H (n + 1)) (T (n + 1)) (H n) (T n))
    (start : H N = h ∧ T N = τ) (stop : Core.Exec x B (.loop t body) (H 0) (T 0) h' τ') :
    Core.Exec x B (.loop t body) h τ h' τ' := by
  obtain ⟨rfl, rfl⟩ := start
  induction N with
  | zero => exact stop
  | succ N ih =>
    exact .loopTrue (step N (by omega)).1 (step N (by omega)).2
      (ih fun n hn => step n (by omega))

/-- **Count-down loops.** If `T n` holds `n` in register `c` for `n ≤ N` and for every `n < N`
the body runs from `(H (n + 1), T (n + 1))` to `(H n, T n)`, then the loop `while nz c do body`
runs from `(H N, T N)` to `(H 0, T 0)`. -/
theorem exec_countdown {c : Fin k} {body : Core.Stmt k} {h h' : Fin (x.length + 2)}
    {τ τ' : Fin k → ℕ} (H : ℕ → Fin (x.length + 2)) (T : ℕ → Fin k → ℕ) (N : ℕ)
    (hc : ∀ n ≤ N, T n c = n)
    (step : ∀ n < N, Core.Exec x B body (H (n + 1)) (T (n + 1)) (H n) (T n))
    (start : H N = h ∧ T N = τ) (stop : H 0 = h' ∧ T 0 = τ') :
    Core.Exec x B (.loop (.nz c) body) h τ h' τ' := by
  obtain ⟨rfl, rfl⟩ := stop
  exact exec_loop_iter H T N
    (fun n hn => ⟨eval_nz_true (by rw [hc (n + 1) hn]; omega), step n hn⟩) start
    (.loopFalse (eval_nz_false (hc 0 (Nat.zero_le _))))

/-! ### Macros -/

/-- **Clearing a register**: `while nz i do dec i`. -/
def clear (i : Fin k) : Core.Stmt k := .loop (.nz i) (.dec i)

/-- **Pouring a register into another**: `while nz j do {dec j; inc a}`. -/
def pour (j a : Fin k) : Core.Stmt k := .loop (.nz j) (.seq (.dec j) (.inc a))

/-- **Pouring a register into two others**: `while nz j do {dec j; inc a; inc u}`. -/
def pour2 (j a u : Fin k) : Core.Stmt k :=
  .loop (.nz j) (.seq (.dec j) (.seq (.inc a) (.inc u)))

/-- **Copying a register** into `a` through `u`: `pour2 j a u; pour u j`. -/
def copy (j a u : Fin k) : Core.Stmt k := .seq (pour2 j a u) (pour u j)

/-- **Truncated subtraction loop**: `while nz b do {dec b; dec a}`. -/
def subLoop (b a : Fin k) : Core.Stmt k := .loop (.nz b) (.seq (.dec b) (.dec a))

/-- **Moving the head back** `r_b` cells: `while nz b do {dec b; left}`. -/
def back (b : Fin k) : Core.Stmt k := .loop (.nz b) (.seq (.dec b) .left)

/-- **Moving the head forward** `r_a` cells, counting in `b` and stopping at a blank:
`while nz a do if inBlank then clear a else {dec a; inc b; right}`. -/
def scan (a b : Fin k) : Core.Stmt k :=
  .loop (.nz a) (.ite .inBlank (clear a) (.seq (.dec a) (.seq (.inc b) .right)))

/-- **Storing the symbol under the head** in `i` (from `0`): `2` for a blank, `1` for `true`,
`0` for `false`. -/
def setSym (i : Fin k) : Core.Stmt k :=
  .ite .inBlank (.seq (.inc i) (.inc i)) (.ite .inTrue (.inc i) .skip)

/-- **Counting the input cells**: `while not inBlank do {inc i; inc b; right}`. -/
def lenLoop (i b : Fin k) : Core.Stmt k :=
  .loop (.not .inBlank) (.seq (.inc i) (.seq (.inc b) .right))

/-- **Halving loop**: `while nz a do {dec a; if nz b then {dec b; inc i} else inc b}`. -/
def halfLoop (a b i : Fin k) : Core.Stmt k :=
  .loop (.nz a) (.seq (.dec a) (.ite (.nz b) (.seq (.dec b) (.inc i)) (.inc b)))

/-- **Copy** `r_i := r_j` with scratch `a, u`: `copy j a u; clear i; pour a i`. -/
def copyOp (i j a u : Fin k) : Core.Stmt k := .seq (copy j a u) (.seq (clear i) (pour a i))

/-- **Addition** `r_i := r_j + r_l` with scratch `a, b, u`. -/
def addOp (i j l a b u : Fin k) : Core.Stmt k :=
  .seq (copy j a u) (.seq (copy l b u) (.seq (clear i) (.seq (pour a i) (pour b i))))

/-- **Truncated subtraction** `r_i := r_j ∸ r_l` with scratch `a, b, u`. -/
def subOp (i j l a b u : Fin k) : Core.Stmt k :=
  .seq (copy j a u) (.seq (copy l b u) (.seq (subLoop b a) (.seq (clear i) (pour a i))))

/-- **Doubling** `r_i := 2 r_i` with scratch `a, u`: `copy i a u; pour a i`. -/
def dblOp (i a u : Fin k) : Core.Stmt k := .seq (copy i a u) (pour a i)

/-- **Halving** `r_i := ⌊r_i / 2⌋` with scratch `a, b`: `pour i a; halfLoop a b i; clear b`. -/
def halfOp (i a b : Fin k) : Core.Stmt k := .seq (pour i a) (.seq (halfLoop a b i) (clear b))

/-- **Reading the input** `r_i := sym x r_j` with scratch `a, b, u`. -/
def readOp (i j a b u : Fin k) : Core.Stmt k :=
  .seq (copy j a u) (.seq (scan a b) (.seq (clear i) (.seq (setSym i) (back b))))

/-- **Reading the input length** `r_i := |x|` with scratch `b`. -/
def lenOp (i b : Fin k) : Core.Stmt k := .seq (clear i) (.seq (lenLoop i b) (back b))

/-- **Preparing `r_i < r_j`**: `r_a := r_j ∸ r_i` with scratch `b, u`. -/
def ltPrep (i j a b u : Fin k) : Core.Stmt k :=
  .seq (copy j a u) (.seq (copy i b u) (subLoop b a))

/-- **Preparing `r_i = r_j`**: `r_a := (r_j ∸ r_i) + (r_i ∸ r_j)` with scratch `b, c, u`. -/
def eqPrep (i j a b c u : Fin k) : Core.Stmt k :=
  .seq (ltPrep i j a b u)
    (.seq (copy i c u) (.seq (copy j b u) (.seq (subLoop b c) (pour c a))))

/-! ### Correctness of the macros -/

section Macros

variable {h : Fin (x.length + 2)} {τ : Fin k → ℕ}

/-- **Clearing.** If `τ i < B`, then `clear i` runs from `τ` to `τ[i ↦ 0]`. -/
theorem exec_clear {i : Fin k} (hi : τ i < B) :
    Core.Exec x B (clear i) h τ h (update τ i 0) :=
  exec_countdown (fun _ => h) (fun n => update τ i n) (τ i) (fun n _ => by regs)
    (fun n hn => exec_of_eq (.dec (by regs)) (by regs_ext)) ⟨rfl, by regs_ext⟩ ⟨rfl, rfl⟩

/-- **Pouring.** If `j ≠ a`, `τ j < B` and `τ a + τ j < B`, then `pour j a` runs from `τ` to
`τ[j ↦ 0][a ↦ τ a + τ j]`. -/
theorem exec_pour {j a : Fin k} (hja : j ≠ a) (hj : τ j < B) (ha : τ a + τ j < B) :
    Core.Exec x B (pour j a) h τ h (update (update τ j 0) a (τ a + τ j)) :=
  exec_countdown (fun _ => h) (fun n => update (update τ j n) a (τ a + (τ j - n))) (τ j)
    (fun n _ => by regs)
    (fun n hn => exec_of_eq (.seq (.dec (by regs)) (.inc (by regs))) (by regs_ext))
    ⟨rfl, by regs_ext⟩ ⟨rfl, by regs_ext⟩

/-- **Pouring into two registers.** For distinct `j, a, u` with `τ j`, `τ a + τ j` and
`τ u + τ j` below `B`, `pour2 j a u` runs from `τ` to
`τ[j ↦ 0][a ↦ τ a + τ j][u ↦ τ u + τ j]`. -/
theorem exec_pour2 {j a u : Fin k} (hja : j ≠ a) (hju : j ≠ u) (hau : a ≠ u) (hj : τ j < B)
    (ha : τ a + τ j < B) (hu : τ u + τ j < B) :
    Core.Exec x B (pour2 j a u) h τ h
      (update (update (update τ j 0) a (τ a + τ j)) u (τ u + τ j)) :=
  exec_countdown (fun _ => h)
    (fun n => update (update (update τ j n) a (τ a + (τ j - n))) u (τ u + (τ j - n))) (τ j)
    (fun n _ => by regs)
    (fun n hn => exec_of_eq (.seq (.dec (by regs)) (.seq (.inc (by regs)) (.inc (by regs))))
      (by regs_ext))
    ⟨rfl, by regs_ext⟩ ⟨rfl, by regs_ext⟩

/-- **Copying.** For distinct `j, a, u` with `τ a = τ u = 0` and `τ j < B`, `copy j a u` runs
from `τ` to `τ[a ↦ τ j]`. -/
theorem exec_copy {j a u : Fin k} (hja : j ≠ a) (hju : j ≠ u) (hau : a ≠ u) (ha : τ a = 0)
    (hu : τ u = 0) (hj : τ j < B) : Core.Exec x B (copy j a u) h τ h (update τ a (τ j)) :=
  exec_of_eq (.seq (exec_pour2 hja hju hau hj (by omega) (by omega))
    (exec_pour hju.symm (by regs) (by regs))) (by regs_ext)

/-- **Truncated subtraction loop.** If `b ≠ a` and `τ b, τ a < B`, then `subLoop b a` runs from
`τ` to `τ[b ↦ 0][a ↦ τ a ∸ τ b]`. -/
theorem exec_subLoop {b a : Fin k} (hba : b ≠ a) (hb : τ b < B) (ha : τ a < B) :
    Core.Exec x B (subLoop b a) h τ h (update (update τ b 0) a (τ a - τ b)) :=
  exec_countdown (fun _ => h) (fun n => update (update τ b n) a (τ a - (τ b - n))) (τ b)
    (fun n _ => by regs)
    (fun n hn => exec_of_eq (.seq (.dec (by regs)) (.dec (by regs))) (by regs_ext))
    ⟨rfl, by regs_ext⟩ ⟨rfl, by regs_ext⟩

/-- **Moving back.** If `τ b < B` and `h = h' + τ b`, then `back b` moves the head from `h` to
`h'` and runs from `τ` to `τ[b ↦ 0]`. -/
theorem exec_back {b : Fin k} {h' : Fin (x.length + 2)} (hb : τ b < B)
    (hh : h.val = h'.val + τ b) : Core.Exec x B (back b) h τ h' (update τ b 0) := by
  have := h.isLt
  have := h'.isLt
  exact exec_countdown (fun n => pos x (h'.val + n)) (fun n => update τ b n) (τ b)
    (fun n _ => by regs)
    (fun n hn => .seq (exec_of_eq (.dec (by regs)) (by regs_ext))
      (exec_left (by simp only [pos_val]; omega)))
    ⟨Fin.ext (by simp only [pos_val]; omega), by regs_ext⟩
    ⟨Fin.ext (by simp only [pos_val]; omega), rfl⟩

/-- **Scanning.** If `a ≠ b`, the head is on the first input cell, `τ a = m < B` and
`τ b = 0`, then `scan a b` moves the head to `1 + min m |x|` and runs from `τ` to
`τ[a ↦ 0][b ↦ min m |x|]`. -/
theorem exec_scan {a b : Fin k} {m : ℕ} (hab : a ≠ b) (hh : h.val = 1) (ha : τ a = m)
    (hm : m < B) (hb : τ b = 0) :
    Core.Exec x B (scan a b) h τ (pos x (1 + min m x.length))
      (update (update τ a 0) b (min m x.length)) := by
  obtain ⟨s, hs⟩ : ∃ s, min m x.length = s := ⟨_, rfl⟩
  rw [hs]
  refine exec_loop_iter (fun n => pos x (1 + s - n))
    (fun n => update (update τ a (m - (s - n))) b (s - n)) s (fun n hn => ⟨?_, ?_⟩)
    ⟨Fin.ext (by simp only [pos_val]; omega), by regs_ext⟩ ?_
  · exact eval_nz_true (by regs)
  · refine .iteFalse (eval_inBlank_false (by simp only [pos_val]; omega)
      (by simp only [pos_val]; omega)) ?_
    exact exec_of_eq (.seq (.dec (by regs))
      (.seq (.inc (by regs)) (exec_right (by simp only [pos_val]; omega)))) (by regs_ext)
  · by_cases hms : m ≤ x.length
    · exact exec_of_eq' (.loopFalse (eval_nz_false (by regs)))
        (Fin.ext (by simp only [pos_val]; omega)) (by regs_ext)
    · exact .loopTrue (eval_nz_true (by regs))
        (.iteTrue (eval_inBlank_true (by simp only [pos_val]; omega)) (exec_clear (by regs)))
        (exec_of_eq' (.loopFalse (eval_nz_false (by regs)))
          (Fin.ext (by simp only [pos_val]; omega)) (by regs_ext))

/-- **Symbols past the end.** `sym x (min m |x|) = sym x m`. -/
theorem sym_min (x : List Bool) (m : ℕ) : sym x (min m x.length) = sym x m := by
  rcases le_total m x.length with hm | hm
  · rw [min_eq_left hm]
  · rw [min_eq_right hm, sym, sym, List.getElem?_eq_none le_rfl, List.getElem?_eq_none hm]

/-- **Storing the symbol.** If `1 ≤ h`, `sym x (h - 1) = v < B` and `τ i = 0`, then
`setSym i` runs from `τ` to `τ[i ↦ v]`. -/
theorem exec_setSym {i : Fin k} {v : ℕ} (hh : 1 ≤ h.val) (hv : sym x (h.val - 1) = v)
    (hi : τ i = 0) (hs : v < B) : Core.Exec x B (setSym i) h τ h (update τ i v) := by
  have hin := inputAt_eq hh
  subst hv
  match hx : x[h.val - 1]? with
  | none =>
    have e : sym x (h.val - 1) = 2 := by simp [sym, hx]
    rw [e] at hs ⊢
    exact .iteTrue (by simp [Core.Test.eval, hin, hx])
      (exec_of_eq (.seq (.inc (by regs)) (.inc (by regs))) (by regs_ext))
  | some false =>
    have e : sym x (h.val - 1) = 0 := by simp [sym, hx]
    rw [e] at hs ⊢
    exact .iteFalse (by simp [Core.Test.eval, hin, hx])
      (.iteFalse (by simp [Core.Test.eval, hin, hx]) (exec_of_eq .skip (by regs_ext)))
  | some true =>
    have e : sym x (h.val - 1) = 1 := by simp [sym, hx]
    rw [e] at hs ⊢
    exact .iteFalse (by simp [Core.Test.eval, hin, hx])
      (.iteTrue (by simp [Core.Test.eval, hin, hx]) (exec_of_eq (.inc (by regs)) (by regs_ext)))

/-- **Counting the input.** If `i ≠ b`, the head is on the first input cell,
`τ i = τ b = 0` and `|x| < B`, then `lenLoop i b` moves the head to `1 + |x|` and runs from `τ`
to `τ[i ↦ |x|][b ↦ |x|]`. -/
theorem exec_lenLoop {i b : Fin k} (hib : i ≠ b) (hh : h.val = 1) (hi : τ i = 0)
    (hb : τ b = 0) (hL : x.length < B) :
    Core.Exec x B (lenLoop i b) h τ (pos x (1 + x.length))
      (update (update τ i x.length) b x.length) := by
  refine exec_loop_iter (fun n => pos x (1 + x.length - n))
    (fun n => update (update τ i (x.length - n)) b (x.length - n)) x.length
    (fun n hn => ⟨?_, ?_⟩) ⟨Fin.ext (by simp only [pos_val]; omega), by regs_ext⟩ ?_
  · exact eval_notInBlank_true (by simp only [pos_val]; omega) (by simp only [pos_val]; omega)
  · exact exec_of_eq (.seq (.inc (by regs))
      (.seq (.inc (by regs)) (exec_right (by simp only [pos_val]; omega)))) (by regs_ext)
  · exact exec_of_eq' (.loopFalse (eval_notInBlank_false (by simp only [pos_val]; omega)))
      (Fin.ext (by simp only [pos_val]; omega)) (by regs_ext)

/-- **Halving loop.** For distinct `a, b, i` with `τ a < B` and `τ b = τ i = 0`,
`halfLoop a b i` runs from `τ` to `τ[a ↦ 0][i ↦ ⌊τ a / 2⌋][b ↦ τ a % 2]`. -/
theorem exec_halfLoop {a b i : Fin k} (hab : a ≠ b) (hai : a ≠ i) (hbi : b ≠ i)
    (ha : τ a < B) (hb : τ b = 0) (hi : τ i = 0) :
    Core.Exec x B (halfLoop a b i) h τ h
      (update (update (update τ a 0) i (τ a / 2)) b (τ a % 2)) := by
  refine exec_countdown (fun _ => h)
    (fun n => update (update (update τ a n) i ((τ a - n) / 2)) b ((τ a - n) % 2)) (τ a)
    (fun n _ => by regs) (fun n hn => .seq (.dec (by regs)) ?_) ⟨rfl, by regs_ext⟩
    ⟨rfl, by regs_ext⟩
  by_cases hp : (τ a - (n + 1)) % 2 = 1
  · exact exec_of_eq (.iteTrue (eval_nz_true (by regs)) (.seq (.dec (by regs)) (.inc (by regs))))
      (by regs_ext)
  · exact exec_of_eq (.iteFalse (eval_nz_false (by regs)) (.inc (by regs))) (by regs_ext)

/-- **Copy.** For user register `i, j` and distinct scratch `a, u` (zero in `τ`) with
`τ i, τ j < B`, `copyOp i j a u` runs from `τ` to `τ[i ↦ τ j]`. -/
theorem exec_copyOp {i j a u : Fin k} (hau : a ≠ u) (hia : i ≠ a) (hiu : i ≠ u) (hja : j ≠ a)
    (hju : j ≠ u) (ha : τ a = 0) (hu : τ u = 0) (hi : τ i < B) (hj : τ j < B) :
    Core.Exec x B (copyOp i j a u) h τ h (update τ i (τ j)) :=
  exec_of_eq (.seq (exec_copy hja hju hau ha hu hj)
    (.seq (exec_clear (by regs)) (exec_pour hia.symm (by regs) (by regs)))) (by regs_ext)

/-- **Addition.** For user registers `i, j, l` and distinct scratch `a, b, u` (zero in `τ`)
with `τ i, τ j, τ l` and `τ j + τ l` below `B`, `addOp i j l a b u` runs from `τ` to
`τ[i ↦ τ j + τ l]`. -/
theorem exec_addOp {i j l a b u : Fin k} (hab : a ≠ b) (hau : a ≠ u) (hbu : b ≠ u)
    (hia : i ≠ a) (hib : i ≠ b) (hiu : i ≠ u) (hja : j ≠ a) (hjb : j ≠ b) (hju : j ≠ u)
    (hla : l ≠ a) (hlb : l ≠ b) (hlu : l ≠ u) (ha : τ a = 0) (hb : τ b = 0) (hu : τ u = 0)
    (hi : τ i < B) (hj : τ j < B) (hl : τ l < B) (hs : τ j + τ l < B) :
    Core.Exec x B (addOp i j l a b u) h τ h (update τ i (τ j + τ l)) :=
  exec_of_eq (.seq (exec_copy hja hju hau ha hu hj)
    (.seq (exec_copy hlb hlu hbu (by regs) (by regs) (by regs))
    (.seq (exec_clear (by regs))
    (.seq (exec_pour hia.symm (by regs) (by regs)) (exec_pour hib.symm (by regs) (by regs))))))
    (by regs_ext)

/-- **Truncated subtraction.** For user registers `i, j, l` and distinct scratch `a, b, u`
(zero in `τ`) with `τ i, τ j, τ l < B`, `subOp i j l a b u` runs from `τ` to
`τ[i ↦ τ j ∸ τ l]`. -/
theorem exec_subOp {i j l a b u : Fin k} (hab : a ≠ b) (hau : a ≠ u) (hbu : b ≠ u)
    (hia : i ≠ a) (hib : i ≠ b) (hiu : i ≠ u) (hja : j ≠ a) (hjb : j ≠ b) (hju : j ≠ u)
    (hla : l ≠ a) (hlb : l ≠ b) (hlu : l ≠ u) (ha : τ a = 0) (hb : τ b = 0) (hu : τ u = 0)
    (hi : τ i < B) (hj : τ j < B) (hl : τ l < B) :
    Core.Exec x B (subOp i j l a b u) h τ h (update τ i (τ j - τ l)) :=
  exec_of_eq (.seq (exec_copy hja hju hau ha hu hj)
    (.seq (exec_copy hlb hlu hbu (by regs) (by regs) (by regs))
    (.seq (exec_subLoop hab.symm (by regs) (by regs))
    (.seq (exec_clear (by regs)) (exec_pour hia.symm (by regs) (by regs))))))
    (by regs_ext)

/-- **Doubling.** For a user register `i` and distinct scratch `a, u` (zero in `τ`) with
`2 τ i < B`, `dblOp i a u` runs from `τ` to `τ[i ↦ 2 τ i]`. -/
theorem exec_dblOp {i a u : Fin k} (hau : a ≠ u) (hia : i ≠ a) (hiu : i ≠ u) (ha : τ a = 0)
    (hu : τ u = 0) (hs : 2 * τ i < B) :
    Core.Exec x B (dblOp i a u) h τ h (update τ i (2 * τ i)) :=
  exec_of_eq (.seq (exec_copy hia hiu hau ha hu (by omega))
    (exec_pour hia.symm (by regs) (by regs))) (by regs_ext)

/-- **Halving.** For a user register `i` and distinct scratch `a, b` (zero in `τ`) with
`τ i < B`, `halfOp i a b` runs from `τ` to `τ[i ↦ ⌊τ i / 2⌋]`. -/
theorem exec_halfOp {i a b : Fin k} (hab : a ≠ b) (hia : i ≠ a) (hib : i ≠ b) (ha : τ a = 0)
    (hb : τ b = 0) (hi : τ i < B) :
    Core.Exec x B (halfOp i a b) h τ h (update τ i (τ i / 2)) :=
  exec_of_eq (.seq (exec_pour hia hi (by omega))
    (.seq (exec_halfLoop hab hia.symm hib.symm (by regs) (by regs) (by regs))
      (exec_clear (by regs)))) (by regs_ext)

/-- **Reading the input.** For user registers `i, j` and distinct scratch `a, b, u` (zero in
`τ`) with `τ i, τ j, sym x (τ j) < B`, and the head on the first input cell, `readOp i j a b u`
runs from `τ` to `τ[i ↦ sym x (τ j)]` and returns the head. -/
theorem exec_readOp {i j a b u : Fin k} (hab : a ≠ b) (hau : a ≠ u) (hbu : b ≠ u)
    (hia : i ≠ a) (hib : i ≠ b) (hiu : i ≠ u) (hja : j ≠ a) (hjb : j ≠ b) (hju : j ≠ u)
    (ha : τ a = 0) (hb : τ b = 0) (hu : τ u = 0) (hi : τ i < B) (hj : τ j < B)
    (hs : sym x (τ j) < B) (hh : h.val = 1) :
    Core.Exec x B (readOp i j a b u) h τ h (update τ i (sym x (τ j))) := by
  have hsym : sym x ((pos x (1 + min (τ j) x.length)).val - 1) = sym x (τ j) := by
    rw [pos_val, show min (1 + min (τ j) x.length) (x.length + 1) - 1 = min (τ j) x.length by
      omega, sym_min]
  exact exec_of_eq (.seq (exec_copy hja hju hau ha hu hj)
    (.seq (exec_scan (m := τ j) hab hh (by regs) hj (by regs))
    (.seq (exec_clear (by regs))
    (.seq (exec_setSym (by simp only [pos_val]; omega) hsym (by regs) hs)
      (exec_back (by regs) (by simp only [pos_val]; regs)))))) (by regs_ext)

/-- **Reading the length.** For a user register `i` and a scratch register `b ≠ i` (zero in
`τ`) with `τ i, |x| < B`, and the head on the first input cell, `lenOp i b` runs from `τ` to
`τ[i ↦ |x|]` and returns the head. -/
theorem exec_lenOp {i b : Fin k} (hib : i ≠ b) (hb : τ b = 0) (hi : τ i < B)
    (hL : x.length < B) (hh : h.val = 1) :
    Core.Exec x B (lenOp i b) h τ h (update τ i x.length) :=
  exec_of_eq (.seq (exec_clear hi)
    (.seq (exec_lenLoop hib hh (by regs) (by regs) hL)
      (exec_back (by regs) (by simp only [pos_val]; regs)))) (by regs_ext)

/-- **Preparing `<`.** For user registers `i, j` and distinct scratch `a, b, u` (zero in `τ`)
with `τ i, τ j < B`, `ltPrep i j a b u` runs from `τ` to `τ[a ↦ τ j ∸ τ i]`. -/
theorem exec_ltPrep {i j a b u : Fin k} (hab : a ≠ b) (hau : a ≠ u) (hbu : b ≠ u)
    (hia : i ≠ a) (hib : i ≠ b) (hiu : i ≠ u) (hja : j ≠ a) (hjb : j ≠ b) (hju : j ≠ u)
    (ha : τ a = 0) (hb : τ b = 0) (hu : τ u = 0) (hi : τ i < B) (hj : τ j < B) :
    Core.Exec x B (ltPrep i j a b u) h τ h (update τ a (τ j - τ i)) :=
  exec_of_eq (.seq (exec_copy hja hju hau ha hu hj)
    (.seq (exec_copy hib hiu hbu (by regs) (by regs) (by regs))
      (exec_subLoop hab.symm (by regs) (by regs)))) (by regs_ext)

/-- **Preparing `=`.** For user registers `i, j` and distinct scratch `a, b, c, u` (zero in
`τ`) with `τ i, τ j < B` and `(τ j ∸ τ i) + (τ i ∸ τ j) < B`, `eqPrep i j a b c u` runs from
`τ` to `τ[a ↦ (τ j ∸ τ i) + (τ i ∸ τ j)]`. -/
theorem exec_eqPrep {i j a b c u : Fin k} (hab : a ≠ b) (hac : a ≠ c) (hau : a ≠ u)
    (hbc : b ≠ c) (hbu : b ≠ u) (hcu : c ≠ u) (hia : i ≠ a) (hib : i ≠ b) (hic : i ≠ c)
    (hiu : i ≠ u) (hja : j ≠ a) (hjb : j ≠ b) (hjc : j ≠ c) (hju : j ≠ u) (ha : τ a = 0)
    (hb : τ b = 0) (hc : τ c = 0) (hu : τ u = 0) (hi : τ i < B) (hj : τ j < B)
    (hs : (τ j - τ i) + (τ i - τ j) < B) :
    Core.Exec x B (eqPrep i j a b c u) h τ h (update τ a ((τ j - τ i) + (τ i - τ j))) :=
  exec_of_eq (.seq (exec_ltPrep hab hau hbu hia hib hiu hja hjb hju ha hb hu hi hj)
    (.seq (exec_copy hic hiu hcu (by regs) (by regs) (by regs))
    (.seq (exec_copy hjb hju hbu (by regs) (by regs) (by regs))
    (.seq (exec_subLoop hbc (by regs) (by regs)) (exec_pour hac.symm (by regs) (by regs))))))
    (by regs_ext)

end Macros

/-! ### The compiler -/

/-- **Number of scratch registers** of compiled programs. -/
def scratch : ℕ := 4

/-- **Extended register file.** The user registers `σ` followed by `scratch` registers holding
`0`. -/
def extRegs {R : ℕ} (σ : Regs R) : Fin (R + scratch) → ℕ :=
  fun i => if h : i.val < R then σ ⟨i, h⟩ else 0

/-- **First scratch register**, `R + 0`. -/
def sA (R : ℕ) : Fin (R + scratch) := Fin.natAdd R ⟨0, by unfold scratch; omega⟩

/-- **Second scratch register**, `R + 1`. -/
def sB (R : ℕ) : Fin (R + scratch) := Fin.natAdd R ⟨1, by unfold scratch; omega⟩

/-- **Third scratch register**, `R + 2`. -/
def sC (R : ℕ) : Fin (R + scratch) := Fin.natAdd R ⟨2, by unfold scratch; omega⟩

/-- **Fourth scratch register**, `R + 3`. -/
def sU (R : ℕ) : Fin (R + scratch) := Fin.natAdd R ⟨3, by unfold scratch; omega⟩

section Registers

variable {R : ℕ}

/-- **User registers are kept.** `extRegs σ (castAdd scratch i) = σ i`. -/
@[simp] theorem extRegs_castAdd (σ : Regs R) (i : Fin R) :
    extRegs σ (Fin.castAdd scratch i) = σ i := by
  unfold extRegs
  rw [dite_eq_left (by rw [Fin.val_castAdd]; exact i.isLt)]
  rfl

/-- **Scratch registers are zero.** `extRegs σ (natAdd R n) = 0`. -/
@[simp] theorem extRegs_natAdd (σ : Regs R) (n : Fin scratch) :
    extRegs σ (Fin.natAdd R n) = 0 := by
  unfold extRegs
  rw [dite_eq_right (by rw [Fin.val_natAdd]; omega)]

/-- **User and scratch registers differ.** `castAdd scratch i ≠ natAdd R n`. -/
theorem castAdd_ne_natAdd (i : Fin R) (n : Fin scratch) :
    Fin.castAdd scratch i ≠ Fin.natAdd R n := by
  have := i.isLt
  exact Fin.ne_of_val_ne (by rw [Fin.val_castAdd, Fin.val_natAdd]; omega)

/-- **Distinct scratch registers differ.** If `m ≠ n`, then `natAdd R m ≠ natAdd R n`. -/
theorem natAdd_ne_natAdd {m n : Fin scratch} (h : m.val ≠ n.val) :
    Fin.natAdd R m ≠ Fin.natAdd R n :=
  Fin.ne_of_val_ne (by rw [Fin.val_natAdd, Fin.val_natAdd]; omega)

/-- **`sA ≠ sB`.** -/
theorem sA_ne_sB : sA R ≠ sB R := natAdd_ne_natAdd (by simp)
/-- **`sA ≠ sC`.** -/
theorem sA_ne_sC : sA R ≠ sC R := natAdd_ne_natAdd (by simp)
/-- **`sA ≠ sU`.** -/
theorem sA_ne_sU : sA R ≠ sU R := natAdd_ne_natAdd (by simp)
/-- **`sB ≠ sC`.** -/
theorem sB_ne_sC : sB R ≠ sC R := natAdd_ne_natAdd (by simp)
/-- **`sB ≠ sU`.** -/
theorem sB_ne_sU : sB R ≠ sU R := natAdd_ne_natAdd (by simp)
/-- **`sC ≠ sU`.** -/
theorem sC_ne_sU : sC R ≠ sU R := natAdd_ne_natAdd (by simp)

/-- **A user register is not `sA`.** -/
theorem castAdd_ne_sA (i : Fin R) : Fin.castAdd scratch i ≠ sA R := castAdd_ne_natAdd i _
/-- **A user register is not `sB`.** -/
theorem castAdd_ne_sB (i : Fin R) : Fin.castAdd scratch i ≠ sB R := castAdd_ne_natAdd i _
/-- **A user register is not `sC`.** -/
theorem castAdd_ne_sC (i : Fin R) : Fin.castAdd scratch i ≠ sC R := castAdd_ne_natAdd i _
/-- **A user register is not `sU`.** -/
theorem castAdd_ne_sU (i : Fin R) : Fin.castAdd scratch i ≠ sU R := castAdd_ne_natAdd i _

/-- **`sA` is zero.** `extRegs σ (sA R) = 0`. -/
theorem extRegs_sA (σ : Regs R) : extRegs σ (sA R) = 0 := extRegs_natAdd σ _
/-- **`sB` is zero.** `extRegs σ (sB R) = 0`. -/
theorem extRegs_sB (σ : Regs R) : extRegs σ (sB R) = 0 := extRegs_natAdd σ _
/-- **`sC` is zero.** `extRegs σ (sC R) = 0`. -/
theorem extRegs_sC (σ : Regs R) : extRegs σ (sC R) = 0 := extRegs_natAdd σ _
/-- **`sU` is zero.** `extRegs σ (sU R) = 0`. -/
theorem extRegs_sU (σ : Regs R) : extRegs σ (sU R) = 0 := extRegs_natAdd σ _

/-- **Updating a user register.**
`extRegs (σ[i ↦ v]) = (extRegs σ)[castAdd scratch i ↦ v]`. -/
theorem extRegs_update (σ : Regs R) (i : Fin R) (v : ℕ) :
    extRegs (update σ i v) = update (extRegs σ) (Fin.castAdd scratch i) v := by
  funext r
  induction r using Fin.addCases with
  | left j =>
    rw [extRegs_castAdd]
    by_cases hj : j = i
    · subst hj; simp
    · have hne : Fin.castAdd scratch j ≠ Fin.castAdd scratch i := fun e =>
        hj (Fin.ext (by have := congrArg Fin.val e; simpa using this))
      rw [update_of_ne hj, update_of_ne hne, extRegs_castAdd]
  | right n =>
    rw [extRegs_natAdd, update_of_ne (castAdd_ne_natAdd i n).symm, extRegs_natAdd]

/-- **Clearing `sA` is the identity.** `(extRegs σ)[sA ↦ 0] = extRegs σ`. -/
theorem update_extRegs_sA (σ : Regs R) : update (extRegs σ) (sA R) 0 = extRegs σ := by
  funext r
  by_cases hr : r = sA R
  · subst hr; rw [update_self, extRegs_sA]
  · rw [update_of_ne hr]

/-- **Clearing the condition register.** If `v < B`, then `clear (sA R)` runs from
`(extRegs σ)[sA ↦ v]` to `extRegs σ`. -/
theorem exec_clear_sA {x : List Bool} {B : ℕ} (σ : Regs R) {v : ℕ} (hv : v < B)
    (h : Fin (x.length + 2)) :
    Core.Exec x B (ToCore.clear (sA R)) h (update (extRegs σ) (sA R) v) h (extRegs σ) :=
  ToCore.exec_of_eq (ToCore.exec_clear (by rw [update_self]; exact hv))
    (by rw [update_idem, update_extRegs_sA])

end Registers

end ToCore

open ToCore

/-- **Compiled primitive statements**, over the user registers followed by the scratch
registers `sA, sB, sC, sU`. -/
def Prim.toCore {R : ℕ} : Prim R → Core.Stmt (R + scratch)
  | .zero i => ToCore.clear (Fin.castAdd scratch i)
  | .inc i => .inc (Fin.castAdd scratch i)
  | .dec i => .dec (Fin.castAdd scratch i)
  | .copy i j => ToCore.copyOp (Fin.castAdd scratch i) (Fin.castAdd scratch j) (sA R) (sU R)
  | .add i j l => ToCore.addOp (Fin.castAdd scratch i) (Fin.castAdd scratch j)
      (Fin.castAdd scratch l) (sA R) (sB R) (sU R)
  | .sub i j l => ToCore.subOp (Fin.castAdd scratch i) (Fin.castAdd scratch j)
      (Fin.castAdd scratch l) (sA R) (sB R) (sU R)
  | .dbl i => ToCore.dblOp (Fin.castAdd scratch i) (sA R) (sU R)
  | .half i => ToCore.halfOp (Fin.castAdd scratch i) (sA R) (sB R)
  | .read i j => ToCore.readOp (Fin.castAdd scratch i) (Fin.castAdd scratch j) (sA R) (sB R)
      (sU R)
  | .len i => ToCore.lenOp (Fin.castAdd scratch i) (sB R)

/-- **Evaluation program of a condition**: it stores `Cond.coreVal` in `sA` (nothing for
parity). -/
def Cond.corePrep {R : ℕ} : Cond R → Core.Stmt (R + scratch)
  | .lt i j => ToCore.ltPrep (Fin.castAdd scratch i) (Fin.castAdd scratch j) (sA R) (sB R) (sU R)
  | .eq i j => ToCore.eqPrep (Fin.castAdd scratch i) (Fin.castAdd scratch j) (sA R) (sB R)
      (sC R) (sU R)
  | .odd _ => .skip
  | .not c => c.corePrep

/-- **Core test of a condition**, read after `Cond.corePrep`: `nz sA` for `lt`, `not (nz sA)`
for `eq`, `odd` of the user register for `odd`, and the negation for `not`. -/
def Cond.coreTest {R : ℕ} : Cond R → Core.Test (R + scratch)
  | .lt _ _ => .nz (sA R)
  | .eq _ _ => .not (.nz (sA R))
  | .odd i => .odd (Fin.castAdd scratch i)
  | .not c => .not c.coreTest

/-- **Value stored by `Cond.corePrep`**: `r_j ∸ r_i` for `lt i j`,
`(r_j ∸ r_i) + (r_i ∸ r_j)` for `eq i j`, `0` for `odd`, and that of `c` for `not c`. -/
def Cond.coreVal {R : ℕ} : Cond R → Regs R → ℕ
  | .lt i j, σ => σ j - σ i
  | .eq i j, σ => (σ j - σ i) + (σ i - σ j)
  | .odd _, _ => 0
  | .not c, σ => c.coreVal σ

/-- **The compiler.** A user program over `R` registers becomes a core program over
`R + scratch` registers; a condition is evaluated into `sA` before a branch or a loop test and
cleared at the start of each branch, each iteration, and after the loop. -/
def Stmt.toCore {R : ℕ} : Stmt R → Core.Stmt (R + scratch)
  | .skip => .skip
  | .prim p => p.toCore
  | .seq s u => .seq s.toCore u.toCore
  | .ite c s u => .seq c.corePrep
      (.ite c.coreTest (.seq (ToCore.clear (sA R)) s.toCore) (.seq (ToCore.clear (sA R)) u.toCore))
  | .loop c body => .seq c.corePrep
      (.seq (.loop c.coreTest (.seq (ToCore.clear (sA R)) (.seq body.toCore c.corePrep)))
        (ToCore.clear (sA R)))

section Simulation

variable {R : ℕ} {x : List Bool} {B : ℕ}

/-- **Bound of the condition value.** If `Bdd B σ`, then `c.coreVal σ < B`. -/
theorem Cond.coreVal_lt (c : Cond R) {σ : Regs R} (hσ : Bdd B σ) : c.coreVal σ < B := by
  induction c with
  | lt i j => have := hσ j; simp only [Cond.coreVal]; omega
  | eq i j => have := hσ i; have := hσ j; simp only [Cond.coreVal]; omega
  | odd i => have := hσ i; simp only [Cond.coreVal]; omega
  | not c ih => simpa only [Cond.coreVal] using ih

/-- **Evaluating a condition.** If `Bdd B σ`, then `c.corePrep` runs from `extRegs σ` to
`(extRegs σ)[sA ↦ c.coreVal σ]`, at any head position. -/
theorem Cond.exec_corePrep (c : Cond R) {σ : Regs R} (hσ : Bdd B σ) (h : Fin (x.length + 2)) :
    Core.Exec x B c.corePrep h (extRegs σ) h (update (extRegs σ) (sA R) (c.coreVal σ)) := by
  have hc : ∀ i, extRegs σ (Fin.castAdd scratch i) < B := fun i => by
    rw [extRegs_castAdd]; exact hσ i
  induction c with
  | lt i j =>
    exact ToCore.exec_of_eq (ToCore.exec_ltPrep sA_ne_sB sA_ne_sU sB_ne_sU (castAdd_ne_sA i)
      (castAdd_ne_sB i) (castAdd_ne_sU i) (castAdd_ne_sA j) (castAdd_ne_sB j) (castAdd_ne_sU j)
      (extRegs_sA σ) (extRegs_sB σ) (extRegs_sU σ) (hc i) (hc j))
      (by simp only [Cond.coreVal, extRegs_castAdd])
  | eq i j =>
    have hs := Cond.coreVal_lt (.eq i j) hσ
    simp only [Cond.coreVal] at hs
    exact ToCore.exec_of_eq (ToCore.exec_eqPrep sA_ne_sB sA_ne_sC sA_ne_sU sB_ne_sC sB_ne_sU
      sC_ne_sU (castAdd_ne_sA i) (castAdd_ne_sB i) (castAdd_ne_sC i) (castAdd_ne_sU i)
      (castAdd_ne_sA j) (castAdd_ne_sB j) (castAdd_ne_sC j) (castAdd_ne_sU j)
      (extRegs_sA σ) (extRegs_sB σ) (extRegs_sC σ) (extRegs_sU σ) (hc i) (hc j)
      (by simp only [extRegs_castAdd]; exact hs))
      (by simp only [Cond.coreVal, extRegs_castAdd])
  | odd i =>
    exact ToCore.exec_of_eq .skip (by simp only [Cond.coreVal]; rw [update_extRegs_sA])
  | not c ih => exact ih

/-- **Testing a condition.** The core test of `c`, read on `(extRegs σ)[sA ↦ c.coreVal σ]`,
is `c.eval σ`. -/
theorem Cond.eval_coreTest (c : Cond R) (σ : Regs R) (h : Fin (x.length + 2)) :
    c.coreTest.eval x h (update (extRegs σ) (sA R) (c.coreVal σ)) = c.eval σ := by
  induction c with
  | lt i j =>
    simp only [Cond.coreTest, Cond.coreVal, Cond.eval, Core.Test.eval, update_self]
    by_cases hlt : σ i < σ j <;> simp [hlt] <;> omega
  | eq i j =>
    simp only [Cond.coreTest, Cond.coreVal, Cond.eval, Core.Test.eval, update_self]
    by_cases he : σ i = σ j
    · simp [he]
    · simp [he]; omega
  | odd i =>
    simp only [Cond.coreTest, Cond.coreVal, Cond.eval, Core.Test.eval,
      update_of_ne (castAdd_ne_sA i), extRegs_castAdd]
  | not c ih => simp only [Cond.coreTest, Cond.coreVal, Cond.eval, Core.Test.eval, ih]

/-- **Simulating a primitive statement.** If `Bdd B σ` and `Bdd B (p.apply x σ)`, then
`p.toCore` runs from `extRegs σ` to `extRegs (p.apply x σ)`, with the head on the first input
cell before and after. -/
theorem Prim.exec_toCore (p : Prim R) {σ : Regs R} (hσ : Bdd B σ)
    (hσ' : Bdd B (p.apply x σ)) :
    Core.Exec x B p.toCore 1 (extRegs σ) 1 (extRegs (p.apply x σ)) := by
  have hc : ∀ i, extRegs σ (Fin.castAdd scratch i) < B := fun i => by
    rw [extRegs_castAdd]; exact hσ i
  cases p with
  | zero i =>
    simp only [Prim.apply, extRegs_update]
    exact ToCore.exec_clear (hc i)
  | inc i =>
    have hs := hσ' i
    simp only [Prim.apply, update_self] at hs
    simp only [Prim.apply, extRegs_update]
    exact ToCore.exec_of_eq (.inc (by rw [extRegs_castAdd]; exact hs))
      (by simp only [extRegs_castAdd])
  | dec i =>
    simp only [Prim.apply, extRegs_update]
    exact ToCore.exec_of_eq (.dec (hc i)) (by simp only [extRegs_castAdd])
  | copy i j =>
    simp only [Prim.apply, extRegs_update]
    exact ToCore.exec_of_eq (ToCore.exec_copyOp sA_ne_sU (castAdd_ne_sA i) (castAdd_ne_sU i)
      (castAdd_ne_sA j) (castAdd_ne_sU j) (extRegs_sA σ) (extRegs_sU σ) (hc i) (hc j))
      (by simp only [extRegs_castAdd])
  | add i j l =>
    have hs := hσ' i
    simp only [Prim.apply, update_self] at hs
    simp only [Prim.apply, extRegs_update]
    exact ToCore.exec_of_eq (ToCore.exec_addOp sA_ne_sB sA_ne_sU sB_ne_sU (castAdd_ne_sA i)
      (castAdd_ne_sB i) (castAdd_ne_sU i) (castAdd_ne_sA j) (castAdd_ne_sB j) (castAdd_ne_sU j)
      (castAdd_ne_sA l) (castAdd_ne_sB l) (castAdd_ne_sU l) (extRegs_sA σ) (extRegs_sB σ)
      (extRegs_sU σ) (hc i) (hc j) (hc l) (by simp only [extRegs_castAdd]; exact hs))
      (by simp only [extRegs_castAdd])
  | sub i j l =>
    simp only [Prim.apply, extRegs_update]
    exact ToCore.exec_of_eq (ToCore.exec_subOp sA_ne_sB sA_ne_sU sB_ne_sU (castAdd_ne_sA i)
      (castAdd_ne_sB i) (castAdd_ne_sU i) (castAdd_ne_sA j) (castAdd_ne_sB j) (castAdd_ne_sU j)
      (castAdd_ne_sA l) (castAdd_ne_sB l) (castAdd_ne_sU l) (extRegs_sA σ) (extRegs_sB σ)
      (extRegs_sU σ) (hc i) (hc j) (hc l))
      (by simp only [extRegs_castAdd])
  | dbl i =>
    have hs := hσ' i
    simp only [Prim.apply, update_self] at hs
    simp only [Prim.apply, extRegs_update]
    exact ToCore.exec_of_eq (ToCore.exec_dblOp sA_ne_sU (castAdd_ne_sA i) (castAdd_ne_sU i)
      (extRegs_sA σ) (extRegs_sU σ) (by simp only [extRegs_castAdd]; exact hs))
      (by simp only [extRegs_castAdd])
  | half i =>
    simp only [Prim.apply, extRegs_update]
    exact ToCore.exec_of_eq (ToCore.exec_halfOp sA_ne_sB (castAdd_ne_sA i) (castAdd_ne_sB i)
      (extRegs_sA σ) (extRegs_sB σ) (hc i))
      (by simp only [extRegs_castAdd])
  | read i j =>
    have hs := hσ' i
    simp only [Prim.apply, update_self] at hs
    simp only [Prim.apply, extRegs_update]
    exact ToCore.exec_of_eq (ToCore.exec_readOp sA_ne_sB sA_ne_sU sB_ne_sU (castAdd_ne_sA i)
      (castAdd_ne_sB i) (castAdd_ne_sU i) (castAdd_ne_sA j) (castAdd_ne_sB j) (castAdd_ne_sU j)
      (extRegs_sA σ) (extRegs_sB σ) (extRegs_sU σ) (hc i) (hc j)
      (by simp only [extRegs_castAdd]; exact hs) (Fin.val_one _))
      (by simp only [extRegs_castAdd])
  | len i =>
    have hs := hσ' i
    simp only [Prim.apply, update_self] at hs
    simp only [Prim.apply, extRegs_update]
    exact ToCore.exec_lenOp (castAdd_ne_sB i) (extRegs_sB σ) (hc i) hs (Fin.val_one _)

/-- **Simulation, with the loop invariant.** If `Exec x B p σ σ'`, then `p.toCore` runs from
`extRegs σ` to `extRegs σ'` with the head on the first input cell before and after; and if
`p = loop c body`, the core loop of `p.toCore` runs from `(extRegs σ)[sA ↦ c.coreVal σ]` to
`(extRegs σ')[sA ↦ c.coreVal σ']`. -/
theorem Exec.toCore_and_loop {p : Stmt R} {σ σ' : Regs R} (hp : Exec x B p σ σ') :
    Core.Exec x B p.toCore 1 (extRegs σ) 1 (extRegs σ') ∧
      ∀ c body, p = .loop c body →
        Core.Exec x B
          (.loop c.coreTest (.seq (ToCore.clear (sA R)) (.seq body.toCore c.corePrep))) 1
          (update (extRegs σ) (sA R) (c.coreVal σ)) 1
          (update (extRegs σ') (sA R) (c.coreVal σ')) := by
  induction hp with
  | skip _ => exact ⟨.skip, fun _ _ e => by cases e⟩
  | prim hσ hσ' => exact ⟨Prim.exec_toCore _ hσ hσ', fun _ _ e => by cases e⟩
  | seq _ _ ih₁ ih₂ => exact ⟨.seq ih₁.1 ih₂.1, fun _ _ e => by cases e⟩
  | iteTrue hc hs ih =>
    exact ⟨.seq (Cond.exec_corePrep _ hs.bdd_left 1)
      (.iteTrue (by rw [Cond.eval_coreTest]; exact hc)
        (.seq (exec_clear_sA _ (Cond.coreVal_lt _ hs.bdd_left) 1) ih.1)),
      fun _ _ e => by cases e⟩
  | iteFalse hc hs ih =>
    exact ⟨.seq (Cond.exec_corePrep _ hs.bdd_left 1)
      (.iteFalse (by rw [Cond.eval_coreTest]; exact hc)
        (.seq (exec_clear_sA _ (Cond.coreVal_lt _ hs.bdd_left) 1) ih.1)),
      fun _ _ e => by cases e⟩
  | loopFalse hσ hc =>
    refine ⟨.seq (Cond.exec_corePrep _ hσ 1)
      (.seq (.loopFalse ?_) (exec_clear_sA _ (Cond.coreVal_lt _ hσ) 1)), fun _ _ e => ?_⟩
    · rw [Cond.eval_coreTest]; exact hc
    · cases e
      exact .loopFalse (by rw [Cond.eval_coreTest]; exact hc)
  | loopTrue hc hb hl ihb ihl =>
    have inner := Core.Exec.loopTrue (by rw [Cond.eval_coreTest]; exact hc)
      (.seq (exec_clear_sA _ (Cond.coreVal_lt _ hb.bdd_left) 1)
        (.seq ihb.1 (Cond.exec_corePrep _ hb.bdd_right 1))) (ihl.2 _ _ rfl)
    exact ⟨.seq (Cond.exec_corePrep _ hb.bdd_left 1)
      (.seq inner (exec_clear_sA _ (Cond.coreVal_lt _ hl.bdd_right) 1)),
      fun _ _ e => by cases e; exact inner⟩

/-- **Simulation.** If `Exec x B p σ σ'`, then the compiled program `p.toCore` runs from the
extended registers `extRegs σ` to `extRegs σ'`, with the input head on the first input cell
before and after, and every incremented core register below `B` and every decremented one
starting below `B`. -/
theorem Exec.toCore {p : Stmt R} {σ σ' : Regs R} (h : Exec x B p σ σ') :
    Core.Exec x B p.toCore 1 (extRegs σ) 1 (extRegs σ') :=
  (Exec.toCore_and_loop h).1

end Simulation

end Cslib.Complexity.LogReg
