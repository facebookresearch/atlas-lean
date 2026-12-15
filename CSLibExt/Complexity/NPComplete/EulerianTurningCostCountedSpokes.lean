/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostSpokeRingSpec
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackClearWords
public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryScale

/-!
# Spokes of one ring in the whole-formula traversal

A ring's generated size is read once. Copy it to the loop counter, run the cyclic-slot scan,
and advance the starting label for the next ring. Clear the loaded size and its copy while
preserving the complete clause-membership table and the total number of ring vertices.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- The single-ring pass followed by resetting the two size registers. -/
noncomputable def emitCountedSpokes (l : Fin 19 ↪ K) : Program K Unit :=
  bind (copy (l 1) (l 16) (l 7)) fun _ =>
    bind (emitSpokeRing l) fun _ => bind (scaleAddUnary (l 1) (l 2) (l 7) 3)
      (fun _ => clearWords [l 1, l 16])

/-- The uniform bound charges every loop body, the size copy, base advance and cleanup. -/
def countedSpokesBound (m N L : ℕ) : ℕ := m * (spokePairBound N L + 1) + 11 * m + 14

/-- The ring pass changes precisely the base, running spoke count, and reverse row word. -/
theorem emitCountedSpokes_run (l : Fin 19 ↪ K) (S : Store K) (rows : List (List Bool))
    (base total j m N L : ℕ)
    (h : SpokeRingRegisters l (update S (l 1) (cnt true m)) rows m base total L)
    (hb : base ≤ N) (ht : total ≤ N) (hN : j + 2 * m ≤ N) (h₀ : S (l 0) = [])
    (h₁ : S (l 1) = []) (h₄ : S (l 4) = cnt true j) (h₁₆ : S (l 16) = [])
    (h₁₇ : S (l 17) = []) (h₁₈ : S (l 18) = []) :
    let vs := spokeRingFree rows base m m
    Works (emitCountedSpokes l) (countedSpokesBound m N L) (update S (l 1) (cnt true m))
      (some ((), update (setTwo S (l 6) (l 4)
        ((bitEncode (spokeRowsFrom total j vs)).reverse ++ S (l 6))
        (cnt true (j + vs.length))) (l 2) (cnt true (base + 3 * m)))) := by
  let A := update S (l 1) (cnt true m)
  let B := update A (l 16) (cnt true m)
  let vs := spokeRingFree rows base m m
  let w := (bitEncode (spokeRowsFrom total j vs)).reverse ++ S (l 6)
  let d := cnt true (j + vs.length)
  let C := setTwo B (l 6) (l 4) w d
  let T := update C (l 2) (cnt true (3 * m + base))
  have ne {i k : Fin 19} (h : i ≠ k) : l i ≠ l k := fun e => h (l.injective e)
  have a (i : Fin 19) (hi : i ≠ 1) : A (l i) = S (l i) := update_of_ne (ne hi) _ _
  have b (i : Fin 19) (hi : i ≠ 16) : B (l i) = A (l i) := update_of_ne (ne hi) _ _
  have c (i : Fin 19) (h₄ : i ≠ 4) (h₆ : i ≠ 6) : C (l i) = B (l i) := by
    simp only [C, setTwo, update_of_ne (ne h₄), update_of_ne (ne h₆)]
  have hCopy := addUnary_run (l 1) (l 16) (l 7) (ne (by decide)) (ne (by decide))
    (ne (by decide)) A m 0 h.size ((a 16 (by decide)).trans h₁₆)
    (h.scratch 7 (by decide) (by decide))
  rw [Nat.add_zero] at hCopy
  have hB : SpokeRingRegisters l B rows m base total L := by
    apply h.frame
    intro i hi
    have hh : ∀ i : Fin 19, i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 5 ∨ (7 ≤ i.val ∧ i.val < 16) →
        i ≠ 16 := by decide
    exact b i (hh i hi)
  have bs (i : Fin 19) (h₁ : i ≠ 1) (h₁₆ : i ≠ 16) : B (l i) = S (l i) :=
    (b i h₁₆).trans (a i h₁)
  have hRing := emitSpokeRing_run l B rows base total j m N L hB hb ht hN
    ((bs 0 (by decide) (by decide)).trans h₀) ((bs 4 (by decide) (by decide)).trans h₄)
    (update_self _ _ _) ((bs 17 (by decide) (by decide)).trans h₁₇)
    ((bs 18 (by decide) (by decide)).trans h₁₈)
  dsimp only at hRing
  rw [bs 6 (by decide) (by decide)] at hRing
  have hc₁ : C (l 1) = cnt true m := (c 1 (by decide) (by decide)).trans hB.size
  have hc₂ : C (l 2) = cnt true base := (c 2 (by decide) (by decide)).trans hB.ringBase
  have hc₇ : C (l 7) = [] := (c 7 (by decide) (by decide)).trans
    (hB.scratch 7 (by decide) (by decide))
  have hAdd := scaleAddUnary_run (l 1) (l 2) (l 7) (ne (by decide)) (ne (by decide))
    (ne (by decide)) 3 C m base hc₁ hc₂ hc₇
  have hClear := clearWords_run [l 1, l 16] T
  have ht₁ : T (l 1) = cnt true m := (update_of_ne (ne (by decide)) _ _).trans hc₁
  have ht₁₆ : T (l 16) = cnt true m := (update_of_ne (ne (by decide)) _ _).trans
    ((c 16 (by decide) (by decide)).trans (update_self _ _ _))
  have hCost : clearWordsBound [l 1, l 16] T = 2 * m + 3 := by
    simp [clearWordsBound, ht₁, ht₁₆, cnt]
    omega
  have hStore : clearWordsStore [l 1, l 16] T =
      update (setTwo S (l 6) (l 4) w d) (l 2) (cnt true (base + 3 * m)) := by
    funext k
    by_cases h1 : k = l 1
    · subst k; simp [clearWordsStore, setTwo, h₁]
    by_cases h16 : k = l 16
    · subst k; simp [clearWordsStore, setTwo, h₁₆]
    by_cases h2 : k = l 2
    · subst k; simp [clearWordsStore, T, Nat.add_comm base]
    by_cases h4 : k = l 4
    · subst k; simp [clearWordsStore, T, C, setTwo]
    by_cases h6 : k = l 6
    · subst k; simp [clearWordsStore, T, C, setTwo]
    simp [clearWordsStore, T, C, B, A, setTwo, h1, h16, h2, h4, h6]
  rw [hCost, hStore] at hClear
  have hTail := bind_some (q := fun _ => clearWords [l 1, l 16]) hAdd hClear
  have hRun := bind_some (q := fun _ => bind (emitSpokeRing l) fun _ =>
    bind (scaleAddUnary (l 1) (l 2) (l 7) 3) (fun _ => clearWords [l 1, l 16]))
    hCopy (bind_some (q := fun _ => bind (scaleAddUnary (l 1) (l 2) (l 7) 3)
      (fun _ => clearWords [l 1, l 16])) hRing hTail)
  refine hRun.mono ?_
  dsimp only [countedSpokesBound]
  omega

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
