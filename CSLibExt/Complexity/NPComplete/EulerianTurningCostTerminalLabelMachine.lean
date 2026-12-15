/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostCornerLabelMachine
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostFoldTerminalSlot
public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryTerms

/-!
# Computing the exact numeric vertex of a terminal slot

Fold the slot as in the cyclic ring definition, then add the ring's vertex base, its junction
count, and twice the folded junction index. The parity flag selects the terminal within the two
adjacent labels. The workspace, slot, size, and base are preserved after each lookup.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

omit [DecidableEq K] in
private theorem reg_ne {i j : Fin 7} (l : Fin 7 ↪ K) (h : i ≠ j) : l i ≠ l j :=
  fun e => h (l.injective e)

/-- Read the base, ring size and local junction index with weights one, one and two. -/
def terminalTerms (l : Fin 7 ↪ K) : List (UnaryTerm (l 6) (l 3)) :=
  let ne {i j : Fin 7} (h : i ≠ j) := fun e => h (l.injective e)
  [(⟨l 5, ne (by decide), ne (by decide)⟩, 1),
    (⟨l 1, ne (by decide), ne (by decide)⟩, 1),
    (⟨l 2, ne (by decide), ne (by decide)⟩, 2)]

/-- Translate the folded index at 2 to a numeric vertex at 6, clearing the index. -/
noncomputable def finishTerminalLabel (l : Fin 7 ↪ K) (evenSlot : Bool) : Program K Unit :=
  bind (addUnaryTerms (l 6) (l 3) (terminalTerms l)) fun _ =>
    bind (pushWord (l 6) (cnt true evenSlot.toNat)) fun _ => clear (l 2)

/-- Compute a terminal's exact vertex label; the parity of the original slot is provided in
finite control. Slots 0 and 1 are the slot and ring size, and slot 5 is the base vertex. -/
noncomputable def terminalLabelProgram (l : Fin 7 ↪ K) (evenSlot : Bool) : Program K Unit :=
  bind (foldTerminalSlot ((Fin.castLEEmb (by decide : 5 ≤ 7)).trans l))
    (fun _ => finishTerminalLabel l evenSlot)

/-- Run the final affine update and clear the folded-index scratch. -/
theorem finishTerminalLabel_run (l : Fin 7 ↪ K) (S : Store K) (b m j : ℕ) (p : Bool)
    (hm : S (l 1) = cnt true m) (hb : S (l 5) = cnt true b) (he₂ : S (l 2) = [])
    (he₃ : S (l 3) = []) (he₆ : S (l 6) = []) :
    Works (finishTerminalLabel l p) (2 * b + 2 * m + 5 * j + 14) (update S (l 2) (cnt true j))
      (some ((), update S (l 6) (cnt true (b + m + 2 * j + p.toNat)))) := by
  let T := update S (l 2) (cnt true j)
  let v := b + m + 2 * j
  let U := update T (l 6) (cnt true v)
  let V := update T (l 6) (cnt true (v + p.toNat))
  have ne {i j : Fin 7} (h : i ≠ j) : l i ≠ l j := reg_ne l h
  have ht₁ : T (l 1) = cnt true m := (update_of_ne (ne (by decide)) _ _).trans hm
  have ht₂ : T (l 2) = cnt true j := update_self _ _ _
  have ht₃ : T (l 3) = [] := (update_of_ne (ne (by decide)) _ _).trans he₃
  have ht₅ : T (l 5) = cnt true b := (update_of_ne (ne (by decide)) _ _).trans hb
  have ht₆ : T (l 6) = [] := (update_of_ne (ne (by decide)) _ _).trans he₆
  have hl (k : K) (n : ℕ) (h : T k = cnt true n) : T k = cnt true (T k).length := by
    simp [h, cnt]
  have hSrc : ∀ z ∈ terminalTerms l, T z.1.val = cnt true (T z.1.val).length := by
    intro z hz
    simp only [terminalTerms, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact hl _ _ ht₅
    · exact hl _ _ ht₁
    · exact hl _ _ ht₂
  have hTerm := addUnaryTerms_run (l 6) (l 3) (ne (by decide)) T (terminalTerms l) 0 ht₆ ht₃ hSrc
  have hSum : unaryTermSum T (terminalTerms l) = v := by
    simp [unaryTermSum, terminalTerms, ht₅, ht₁, ht₂, cnt, v, Nat.add_assoc]
  have hBound : unaryTermBound T (terminalTerms l) = 2 * b + 2 * m + 4 * j + 12 := by
    simp [unaryTermBound, terminalTerms, ht₅, ht₁, ht₂, cnt]
    omega
  rw [hSum, hBound, Nat.zero_add] at hTerm
  have hu₆ : U (l 6) = cnt true v := update_self _ _ _
  have hPush := pushWord_run (l 6) (cnt true p.toNat) U
  have hadd : cnt true p.toNat ++ cnt true v = cnt true (v + p.toNat) := by
    rw [Nat.add_comm v]
    exact (List.replicate_add _ _ _).symm
  rw [hu₆, hadd] at hPush
  have hh : update U (l 6) (cnt true (v + p.toNat)) = V := by simp only [U, V, update_idem]
  rw [hh] at hPush
  have hClear := clear_run (l 2) V
  have hv₂ : V (l 2) = cnt true j := (update_of_ne (ne (by decide)) _ _).trans ht₂
  have hvLen : (V (l 2)).length = j := by simp [hv₂, cnt]
  have hOut : update V (l 2) [] = update S (l 6) (cnt true (v + p.toNat)) := by
    funext k
    by_cases hk₂ : k = l 2
    · subst k; simp [he₂]
    by_cases hk₆ : k = l 6
    · subst k; simp [V]
    simp only [V, T, update_of_ne hk₂, update_of_ne hk₆]
  rw [hvLen, hOut] at hClear
  have hLast := bind_some (q := fun _ => clear (l 2)) hPush hClear
  have h := bind_some (q := fun _ => bind (pushWord (l 6) (cnt true p.toNat))
    (fun _ => clear (l 2))) hTerm hLast
  exact h.mono (by omega)

/-- The actual machine returns the exact dense label with an input-relative bound in generated
unary counts. The cyclic-slot parity must be that of the original, before folding. -/
theorem terminalLabelProgram_run (l : Fin 7 ↪ K) (S : Store K) (s m b : ℕ) (p : Bool)
    (hs : S (l 0) = cnt true s) (hm : S (l 1) = cnt true m) (hb : S (l 5) = cnt true b)
    (he₂ : S (l 2) = []) (he₃ : S (l 3) = []) (he₄ : S (l 4) = []) (he₆ : S (l 6) = []) :
    Works (terminalLabelProgram l p) (2 * b + 6 * m + 9 * s + 22) S
      (some ((), update S (l 6) (cnt true (terminalLabel b m s p)))) := by
  let q := (Fin.castLEEmb (by decide : 5 ≤ 7)).trans l
  let j := if s < m then s else s - m
  have hFold := foldTerminalSlot_run q S s m hs hm he₂ he₃ he₄
  have hFinish := finishTerminalLabel_run l S b m j p hm hb he₂ he₃ he₆
  have h := bind_some (q := fun _ => finishTerminalLabel l p) hFold hFinish
  refine h.mono ?_
  have hj : j ≤ s := by dsimp only [j]; split <;> omega
  omega

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
