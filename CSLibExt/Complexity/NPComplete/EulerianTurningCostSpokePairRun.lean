/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostSpokePairMachine

/-!
# Bounded run for a two-slot spoke visit

The same read-only ring and clause registers support both decisions. Only the shared wire
index and row accumulator change; the loaded slot is reclaimed before the next iteration.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- Fixed ring information and empty scratch common to both visits. -/
structure SpokeRingRegisters (l : Fin 19 ↪ K) (S : Store K) (rows : List (List Bool))
    (m base total L : ℕ) : Prop where
  size : S (l 1) = cnt true m
  ringBase : S (l 2) = cnt true base
  inputBase : S (l 3) = cnt true total
  table : S (l 5) = rows.flatMap delimit
  tableBound : (S (l 5)).length ≤ L
  scratch : ∀ i : Fin 19, 7 ≤ i.val → i.val < 16 → S (l i) = []

omit [DecidableEq K] in
/-- The fixed-ring premise transfers through an update confined to counters and the accumulator. -/
theorem SpokeRingRegisters.frame {l : Fin 19 ↪ K} {S T : Store K} {rows : List (List Bool)}
    {m base total L : ℕ} (h : SpokeRingRegisters l S rows m base total L)
    (hf : ∀ i : Fin 19, i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 5 ∨ (7 ≤ i.val ∧ i.val < 16) →
      T (l i) = S (l i)) : SpokeRingRegisters l T rows m base total L := by
  exact ⟨(hf 1 (by decide)).trans h.size, (hf 2 (by decide)).trans h.ringBase,
    (hf 3 (by decide)).trans h.inputBase, (hf 5 (by decide)).trans h.table,
    by rw [hf 5 (by decide)]; exact h.tableBound,
    fun i ha hb => (hf i (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, hb⟩))))).trans (h.scratch i ha hb)⟩

/-- The actual program for the odd half first increments, then clears, the loaded slot. -/
theorem emitOddSpoke_run (l : Fin 19 ↪ K) (S : Store K) (rows : List (List Bool))
    (m base total j s N L : ℕ) (h : SpokeRingRegisters l S rows m base total L)
    (h₀ : S (l 0) = cnt true s) (h₄ : S (l 4) = cnt true j)
    (hs : s + 1 ≤ N) (hm : m ≤ N) (hb : base ≤ N) (ht : total ≤ N) (hj : j ≤ N) :
    let v := terminalLabel base m (s + 1) false
    Works (emitOddSpoke l) (spokeSlotBound N L + s + 3) S
      (some ((), update (setTwo S (l 6) (l 4)
        ((spokeSlotFragment rows total j v).reverse ++ S (l 6))
        (cnt true (spokeSlotNext rows j v))) (l 0) [])) := by
  let p := spokePairPortLayout l
  let v := terminalLabel base m (s + 1) false
  let w := (spokeSlotFragment rows total j v).reverse ++ S (l 6)
  let n := spokeSlotNext rows j v
  let A := update S (l 0) (cnt true (s + 1))
  let T := setTwo A (l 6) (l 4) w (cnt true n)
  have ne {i k : Fin 19} (h : i ≠ k) : l i ≠ l k := fun e => h (l.injective e)
  have ha (i : Fin 19) (hi : i ≠ 0) : A (l i) = S (l i) := update_of_ne (ne hi) _ _
  have hA : SpokeRingRegisters l A rows m base total L := by
    apply h.frame
    intro i hi
    have hn : ∀ i : Fin 19, i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 5 ∨ (7 ≤ i.val ∧ i.val < 16) →
        i ≠ 0 := by decide
    exact ha i (hn i hi)
  have hc := pushWord_run (l 0) [true] S
  rw [h₀] at hc
  have hPush : Works (pushWord (l 0) [true]) 1 S (some ((), A)) := hc
  have hSlot := emitSpokeSlot_run p A rows (s + 1) m base total j N L false hs hm hb ht hj
    (update_self _ _ _) hA.size hA.ringBase hA.inputBase ((ha 4 (by decide)).trans h₄)
    hA.table hA.tableBound (fun i hi => hA.scratch (Fin.castLE (by decide) i) hi i.isLt)
  have ha₆ : A (p 6) = S (l 6) := ha 6 (by decide)
  rw [ha₆] at hSlot
  have hClear := clear_run (l 0) T
  have ht₀ : T (l 0) = cnt true (s + 1) := by simp [T, setTwo, A]
  have hLen : (T (l 0)).length = s + 1 := by simp [ht₀, cnt]
  have hStore : update T (l 0) [] = update (setTwo S (l 6) (l 4) w (cnt true n)) (l 0) [] := by
    funext x
    by_cases h0 : x = l 0
    · subst x; simp
    by_cases h4 : x = l 4
    · subst x; simp [T, setTwo]
    by_cases h6 : x = l 6
    · subst x; simp [T, setTwo]
    simp only [T, A, setTwo, update_of_ne h0, update_of_ne h4, update_of_ne h6]
  rw [hLen, hStore] at hClear
  have hRun := bind_some (q := fun _ => bind (emitSpokeSlot p false) (fun _ => clear (l 0)))
    hPush (bind_some (q := fun _ => clear (l 0)) hSlot hClear)
  exact hRun.mono (by omega)

/-- The exact time bound for visiting the even and odd slots. -/
def spokePairBound (N L : ℕ) : ℕ := 2 * spokeSlotBound N L + 3 * N + 20

/-- One counted-loop body prints the canonical rows of these two original slots and returns
exactly the next wire count. All intermediate scratch, including the slot, is restored. -/
theorem emitSpokePair_run (l : Fin 19 ↪ K) (S : Store K) (rows : List (List Bool))
    (m base total j i N L : ℕ) (h : SpokeRingRegisters l S rows m base total L)
    (h₀ : S (l 0) = []) (h₄ : S (l 4) = cnt true j) (hDone : S (l 17) = cnt true (i + 1))
    (hZero : S (l 18) = []) (hs : 2 * i + 1 ≤ N) (hm : m ≤ N) (hb : base ≤ N)
    (ht : total ≤ N) (hj : j + 1 ≤ N) :
    let vs := spokePairFree rows base m i
    Works (emitSpokePair l) (spokePairBound N L) S
      (some ((), setTwo S (l 6) (l 4) ((bitEncode (spokeRowsFrom total j vs)).reverse ++ S (l 6))
        (cnt true (j + vs.length)))) := by
  let p := spokePairPortLayout l
  let r := spokePairSlotIndices.trans l
  let v := (spokePairLabels base m i).1
  let u := (spokePairLabels base m i).2
  let k := spokeSlotNext rows j v
  let e := spokeSlotFragment rows total j v
  let f := spokeSlotFragment rows total k u
  let A := update S (l 0) (cnt true (2 * i))
  let B := setTwo A (l 6) (l 4) (e.reverse ++ S (l 6)) (cnt true k)
  have ne {a b : Fin 19} (h : a ≠ b) : l a ≠ l b := fun e => h (l.injective e)
  have hSlot := capLeftLabel_run r S 0 i hDone hZero h₀ (h.scratch 9 (by decide) (by decide))
  simp only [Nat.mul_zero, Nat.zero_add] at hSlot
  have ha (a : Fin 19) (ha : a ≠ 0) : A (l a) = S (l a) := update_of_ne (ne ha) _ _
  have hKeep (a : Fin 19) (ha : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 5 ∨
      (7 ≤ a.val ∧ a.val < 16)) : a ≠ 0 ∧ a ≠ 4 ∧ a ≠ 6 := by
    have h : ∀ a : Fin 19, a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 5 ∨
        (7 ≤ a.val ∧ a.val < 16) → a ≠ 0 ∧ a ≠ 4 ∧ a ≠ 6 := by decide
    exact h a ha
  have hA : SpokeRingRegisters l A rows m base total L := h.frame (fun a hₐ => ha a (hKeep a hₐ).1)
  have hEven := emitSpokeSlot_run p A rows (2 * i) m base total j N L true (by omega) hm hb ht
    (by omega) (update_self _ _ _) hA.size hA.ringBase hA.inputBase ((ha 4 (by decide)).trans h₄)
    hA.table hA.tableBound (fun d hd => hA.scratch (Fin.castLE (by decide) d) hd d.isLt)
  have ha₆ : A (p 6) = S (l 6) := ha 6 (by decide)
  rw [ha₆] at hEven
  have hB : SpokeRingRegisters l B rows m base total L := by
    apply h.frame
    intro a hₐ
    obtain ⟨h0, h4, h6⟩ := hKeep a hₐ
    simp only [B, setTwo, update_of_ne (ne h4), update_of_ne (ne h6), ha a h0]
  have hb₀ : B (l 0) = cnt true (2 * i) := by simp [B, A, setTwo]
  have hb₄ : B (l 4) = cnt true k := update_self _ _ _
  have hk : k ≤ N := (spokeSlotNext_le _ _ _).trans hj
  have hOdd := emitOddSpoke_run l B rows m base total k (2 * i) N L hB hb₀ hb₄ hs hm hb ht hk
  have hb₆ : B (l 6) = e.reverse ++ S (l 6) := by simp [B, setTwo]
  rw [hb₆] at hOdd
  have hd := spokePairFragments_eq rows base m i total j
  change e ++ f = _ ∧ spokeSlotNext rows k u = _ at hd
  have hOut : update (setTwo B (l 6) (l 4) (f.reverse ++ (e.reverse ++ S (l 6)))
      (cnt true (spokeSlotNext rows k u))) (l 0) [] =
      setTwo S (l 6) (l 4)
        ((bitEncode (spokeRowsFrom total j (spokePairFree rows base m i))).reverse ++ S (l 6))
        (cnt true (j + (spokePairFree rows base m i).length)) := by
    rw [hd.2, ← hd.1, List.reverse_append, List.append_assoc]
    funext x
    by_cases h0 : x = l 0
    · subst x; simp [setTwo, h₀]
    by_cases h4 : x = l 4
    · subst x; simp [setTwo]
    by_cases h6 : x = l 6
    · subst x; simp [setTwo]
    simp only [B, A, setTwo, update_of_ne h0, update_of_ne h4, update_of_ne h6]
  change Works (emitOddSpoke l) _ B (some ((), update
    (setTwo B (l 6) (l 4) (f.reverse ++ (e.reverse ++ S (l 6)))
      (cnt true (spokeSlotNext rows k u))) (l 0) [])) at hOdd
  rw [hOut] at hOdd
  have hRun := bind_some (q := fun _ => bind (emitSpokeSlot p true) (fun _ => emitOddSpoke l))
    hSlot (bind_some (q := fun _ => emitOddSpoke l) hEven hOdd)
  refine hRun.mono ?_
  dsimp only [spokePairBound]
  omega

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
