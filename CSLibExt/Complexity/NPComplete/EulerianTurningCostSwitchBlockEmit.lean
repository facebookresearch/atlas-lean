/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostSwitchPairEmit

/-!
# Traversing the two finite wire intervals of one switch block

The inner pass holds the first wire fixed and visits every possible second wire. The outer pass
preserves an original wire-count copy and provides it anew for each inner pass. The exact output
omits equal pairs and uses the same traversal order as the fixed routing construction.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- The words for one first-wire choice. -/
def switchRowWord (n i : ℕ) : List Bool := (List.range n).flatMap (switchFragment i)

/-- The word for one complete ordered distinct-pair block. -/
def switchBlockWord (n : ℕ) : List Bool := (List.range n).flatMap (switchRowWord n)

/-- The body reads the first and second done counts, omitting the inner counter itself. -/
def switchPairLayoutIndices : Fin 7 ↪ Fin 8 where
  toFun i := if i = 0 then 0 else ⟨i.val + 1, by have := i.isLt; omega⟩
  inj' := by decide

/-- Keep the first wire at 0, iterate second wires with slots 1–2, and output to 7. -/
noncomputable def emitSwitchRow (l : Fin 8 ↪ K) : Program K Unit :=
  forUnary (l 1) (l 2) (emitSwitchPair (switchPairLayoutIndices.trans l))

/-- The bounded inner traversal prints one complete fixed-first-wire row. -/
theorem emitSwitchRow_run (l : Fin 8 ↪ K) (S : Store K) (n i : ℕ) (hi : i < n)
    (h₀ : S (l 0) = cnt true (i + 1)) (h₁ : S (l 1) = cnt true n) (h₂ : S (l 2) = [])
    (he : ∀ j : Fin 8, 3 ≤ j.val → j.val < 7 → S (l j) = []) :
    Works (emitSwitchRow l) (n * (9 * n + 19) + n + 2) S
      (some ((), update S (l 7) ((switchRowWord n i).reverse ++ S (l 7)))) := by
  let p := switchPairLayoutIndices.trans l
  have ne {a b : Fin 8} (h : a ≠ b) : l a ≠ l b := fun e => h (l.injective e)
  have hd (j : ℕ) (hj : j < n) (T : Store K) (_ : T (l 1) = cnt true (n - 1 - j))
      (ht : T (l 2) = cnt true (j + 1))
      (hf : ∀ k, k ≠ l 1 → k ≠ l 2 → k ≠ l 7 → T k = S k) :
      Works (emitSwitchPair p) (9 * n + 18) T
        (some ((), update T (l 7) ((switchFragment i j).reverse ++ T (l 7)))) := by
    have ht₀ : T (p 0) = cnt true (i + 1) :=
      (hf _ (ne (by decide)) (ne (by decide)) (ne (by decide))).trans h₀
    have hwork (k : Fin 7) (hk : 2 ≤ k.val) (hk' : k.val < 6) : T (p k) = [] := by
      let r := switchPairLayoutIndices k
      have hn : ∀ x : Fin 7, 2 ≤ x.val → x.val < 6 →
          3 ≤ (switchPairLayoutIndices x).val ∧ (switchPairLayoutIndices x).val < 7 := by decide
      obtain ⟨hr, hr'⟩ := hn k hk hk'
      have hne (d : Fin 8) (hd : d.val < 3 ∨ 7 ≤ d.val) : r ≠ d := by
        intro h
        have hh := congrArg Fin.val h
        change r.val = d.val at hh
        omega
      exact (hf _ (ne (hne 1 (by decide))) (ne (hne 2 (by decide)))
        (ne (hne 7 (by decide)))).trans (he r hr hr')
    exact (emitSwitchPair_run p T i j ht₀ ht hwork).mono (by omega)
  exact forUnary_emit_run (l 1) (l 2) (l 7) (ne (by decide)) (ne (by decide)) (ne (by decide))
    (emitSwitchPair p) n (9 * n + 18) S h₁ h₂ (switchFragment i) hd

/-- The inner traversal's registers inside the outer block layout. -/
def switchRowLayoutIndices : Fin 8 ↪ Fin 11 where
  toFun i := if i = 7 then 10 else ⟨i.val + 2, by have := i.isLt; omega⟩
  inj' := by decide

/-- Make a fresh inner count from slot 0, write the row, and restore the temporary copy. -/
noncomputable def emitSwitchBlockRow (l : Fin 11 ↪ K) : Program K Unit :=
  bind (copy (l 0) (l 3) (l 9)) fun _ =>
    bind (emitSwitchRow (switchRowLayoutIndices.trans l)) (fun _ => clear (l 3))

/-- One outer-loop iteration, including the copy that initializes the inner loop. -/
theorem emitSwitchBlockRow_run (l : Fin 11 ↪ K) (S : Store K) (n i : ℕ) (hi : i < n)
    (h₀ : S (l 0) = cnt true n) (h₂ : S (l 2) = cnt true (i + 1))
    (he : ∀ j : Fin 11, 3 ≤ j.val → j.val < 10 → S (l j) = []) :
    Works (emitSwitchBlockRow l) (n * (9 * n + 19) + 4 * n + 5) S
      (some ((), update S (l 10) ((switchRowWord n i).reverse ++ S (l 10)))) := by
  let p := switchRowLayoutIndices.trans l
  let T := update S (l 3) (cnt true n)
  let w := (switchRowWord n i).reverse ++ S (l 10)
  let U := update T (l 10) w
  have ne {a b : Fin 11} (h : a ≠ b) : l a ≠ l b := fun e => h (l.injective e)
  have hCopy := addUnary_run (l 0) (l 3) (l 9) (ne (by decide)) (ne (by decide))
    (ne (by decide)) S n 0 h₀ (he 3 (by decide) (by decide)) (he 9 (by decide) (by decide))
  rw [Nat.add_zero] at hCopy
  have ht (j : Fin 11) (hj : j ≠ 3) : T (l j) = S (l j) := update_of_ne (ne hj) _ _
  have hwork (j : Fin 8) (hj : 3 ≤ j.val) (hj' : j.val < 7) : T (p j) = [] := by
    let k := switchRowLayoutIndices j
    have h : ∀ j : Fin 8, 3 ≤ j.val → j.val < 7 →
        4 ≤ (switchRowLayoutIndices j).val ∧ (switchRowLayoutIndices j).val < 10 := by decide
    obtain ⟨hk, hk'⟩ := h j hj hj'
    exact (ht k (fun e => by have h := congrArg Fin.val e; omega)).trans (he _ (by omega) hk')
  have hRow := emitSwitchRow_run p T n i hi ((ht 2 (by decide)).trans h₂) (update_self _ _ _)
    ((ht 4 (by decide)).trans (he 4 (by decide) (by decide))) hwork
  have hOut : T (p 7) = S (l 10) := ht 10 (by decide)
  rw [hOut] at hRow
  have hc := clear_run (l 3) U
  have hU : U (l 3) = cnt true n := (update_of_ne (ne (by decide)) _ _).trans (update_self _ _ _)
  have hUlen : (U (l 3)).length = n := by simp [hU, cnt]
  have hStore : update U (l 3) [] = update S (l 10) w := by
    funext x
    by_cases h₃ : x = l 3
    · subst x; simp [he 3 (by decide) (by decide)]
    by_cases h₁₀ : x = l 10
    · subst x; simp [U]
    simp only [U, T, update_of_ne h₃, update_of_ne h₁₀]
  rw [hUlen, hStore] at hc
  have h := bind_some (q := fun _ => bind (emitSwitchRow p) (fun _ => clear (l 3)))
    hCopy (bind_some (q := fun _ => clear (l 3)) hRow hc)
  exact h.mono (by omega)

/-- The complete ordered-pair block. Slot 0 keeps `n`, slot 1 is its outer-loop copy. -/
noncomputable def emitSwitchBlock (l : Fin 11 ↪ K) : Program K Unit :=
  forUnary (l 1) (l 2) (emitSwitchBlockRow l)

/-- The bounded outer traversal scans all distinct ordered switch pairs with exact output. -/
theorem emitSwitchBlock_run (l : Fin 11 ↪ K) (S : Store K) (n : ℕ)
    (h₀ : S (l 0) = cnt true n) (h₁ : S (l 1) = cnt true n) (h₂ : S (l 2) = [])
    (he : ∀ j : Fin 11, 3 ≤ j.val → j.val < 10 → S (l j) = []) :
    Works (emitSwitchBlock l) (n * (n * (9 * n + 19) + 4 * n + 6) + n + 2) S
      (some ((), update S (l 10) ((switchBlockWord n).reverse ++ S (l 10)))) := by
  let B := n * (9 * n + 19) + 4 * n + 5
  have ne {a b : Fin 11} (h : a ≠ b) : l a ≠ l b := fun e => h (l.injective e)
  have hBody (i : ℕ) (hi : i < n) (T : Store K) (_ : T (l 1) = cnt true (n - 1 - i))
      (ht : T (l 2) = cnt true (i + 1))
      (hT : ∀ k, k ≠ l 1 → k ≠ l 2 → k ≠ l 10 → T k = S k) :
      Works (emitSwitchBlockRow l) B T
        (some ((), update T (l 10) ((switchRowWord n i).reverse ++ T (l 10)))) := by
    have hwork (j : Fin 11) (hj : 3 ≤ j.val) (hj' : j.val < 10) : T (l j) = [] := by
      have hn (i : Fin 11) (hi : i.val < 3 ∨ 10 ≤ i.val) : j ≠ i := by
        intro e
        have hh := congrArg Fin.val e
        omega
      exact (hT _ (ne (hn 1 (by decide))) (ne (hn 2 (by decide))) (ne (hn 10 (by decide)))).trans
        (he j hj hj')
    exact emitSwitchBlockRow_run l T n i hi
      ((hT _ (ne (by decide)) (ne (by decide)) (ne (by decide))).trans h₀) ht hwork
  exact forUnary_emit_run (l 1) (l 2) (l 10) (ne (by decide)) (ne (by decide)) (ne (by decide))
    (emitSwitchBlockRow l) n B S h₁ h₂ (switchRowWord n) hBody

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
