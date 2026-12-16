/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostCostRowMachine
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostCostPortMachine
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackClearWords
public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryCompare
import Mathlib.Tactic.FinCases

/-!
# Bounded emission of one sparse cost candidate

The nonadjacency check is finite control on the two fixed ports. For eligible ports calculate
both global edge indices, compare their generated counts, and retain the increasing orientation.
Exactly the selected records are written, with all temporary counts reclaimed.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

-- The row writer reads the junction, two edge labels and the one count.
def costPairPrintIndices : Fin 9 ↪ Fin 12 where
  toFun i := match i.val with
    | 0 => 0
    | 1 => 5
    | 2 => 6
    | 3 => 4
    | 8 => 11
    | _ => ⟨i.val + 3, by have := i.isLt; omega⟩
  inj' := by decide

-- A validated loaded candidate is tested by its numeric labels, not by its cyclic port names.
def costPairCompareIndices : Fin 5 ↪ Fin 12 where
  toFun i := ⟨i.val + 5, by have := i.isLt; omega⟩
  inj' := by decide

-- Branching on the actual comparison keeps the size of the emitted frame exact.
noncomputable def finishCostPair (l : Fin 12 ↪ K) : Program K Unit :=
  bind (unaryLe (costPairCompareIndices.trans l)) fun sorted =>
    bind (if sorted then emitCostRow (costPairPrintIndices.trans l) else pure ())
      (fun _ => clearWords [l 5, l 6])

-- The ordered form of the already selected pair.
def sortedCostFragment (v a b : ℕ) : List Bool :=
  if a ≤ b then delimit (bitEncode ((v, a, b, 1, 1) : ℕ × ℕ × ℕ × ℕ × ℕ)) else []

-- Includes the comparison, optional row write, and cleanup of both labels.
def finishCostPairBound (M : ℕ) : ℕ := 5 * (M * (2 * M + 3) + 6 * M + 5) + 9 * M + 13

-- The cost output is the only change relative to the state before loading the two labels.
theorem finishCostPair_run (l : Fin 12 ↪ K) (S : Store K) (v a b M : ℕ)
    (hv : v ≤ M) (ha : a ≤ M) (hb : b ≤ M) (hM : 1 ≤ M)
    (h₀ : S (l 0) = cnt true v) (h₄ : S (l 4) = cnt true 1)
    (he : ∀ i : Fin 12, 5 ≤ i.val → i.val < 11 → S (l i) = []) :
    Works (finishCostPair l) (finishCostPairBound M)
      (setTwo S (l 5) (l 6) (cnt true a) (cnt true b))
      (some ((), update S (l 11) ((sortedCostFragment v a b).reverse ++ S (l 11)))) := by
  let p := costPairCompareIndices.trans l
  let q := costPairPrintIndices.trans l
  let T := setTwo S (l 5) (l 6) (cnt true a) (cnt true b)
  let f := sortedCostFragment v a b
  let w := f.reverse ++ S (l 11)
  let U := update T (l 11) w
  have ne {i j : Fin 12} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have ht (i : Fin 12) (h5 : i ≠ 5) (h6 : i ≠ 6) : T (l i) = S (l i) := by
    simp only [T, setTwo, update_of_ne (ne h5), update_of_ne (ne h6)]
  have ht₅ : T (l 5) = cnt true a := by simp [T, setTwo]
  have ht₆ : T (l 6) = cnt true b := update_self _ _ _
  have he' (i : Fin 12) (h7 : 7 ≤ i.val) (h11 : i.val < 11) : T (l i) = [] := by
    have hn (j : Fin 12) (hj : j.val < 7) : i ≠ j := by
      intro h
      have he := congrArg Fin.val h
      omega
    exact (ht i (hn 5 (by decide)) (hn 6 (by decide))).trans (he i (by omega) h11)
  have hCmp := unaryLe_run p T a b ht₅ ht₆ (he' 7 (by decide) (by decide))
    (he' 8 (by decide) (by decide)) (he' 9 (by decide) (by decide))
  have hWork (i : Fin 4) : T (costRowWork q i) = [] := by
    fin_cases i
    · exact he' 7 (by decide) (by decide)
    · exact he' 8 (by decide) (by decide)
    · exact he' 9 (by decide) (by decide)
    · exact he' 10 (by decide) (by decide)
  let B := 5 * (M * (2 * M + 3) + 6 * M + 5) + 3
  have hPrint : Works (if decide (a ≤ b) then emitCostRow q else pure ()) B T (some ((), U)) := by
    by_cases h : a ≤ b
    · have hRun := emitCostRow_run q T v a b M hv ha hb hM
        ((ht 0 (by decide) (by decide)).trans h₀) ht₅ ht₆
        ((ht 4 (by decide) (by decide)).trans h₄) hWork
      have ht₁₁ : T (q 8) = S (l 11) := ht 11 (by decide) (by decide)
      rw [ht₁₁, show q 8 = l 11 from rfl] at hRun
      simpa only [decide_eq_true h, ite_true, B, U, w, f, sortedCostFragment, ite_eq_left h]
        using hRun
    · have hU : U = T := by
        have hT : S (l 11) = T (l 11) := (ht 11 (by decide) (by decide)).symm
        simp only [U, w, f, sortedCostFragment, ite_eq_right h, List.reverse_nil,
          List.nil_append, hT, update_eq_self]
      rw [hU]
      have hRun := (pure_run () T).mono (show 1 ≤ B by dsimp only [B]; omega)
      simpa only [decide_eq_false h, Bool.false_eq_true, ite_false] using hRun
  have hClear := clearWords_run [l 5, l 6] U
  have hu₅ : U (l 5) = cnt true a := (update_of_ne (ne (by decide)) _ _).trans ht₅
  have hu₆ : U (l 6) = cnt true b := (update_of_ne (ne (by decide)) _ _).trans ht₆
  have hCost : clearWordsBound [l 5, l 6] U = a + b + 3 := by
    simp [clearWordsBound, hu₅, hu₆, cnt]
    omega
  have hStore : clearWordsStore [l 5, l 6] U = update S (l 11) w := by
    funext k
    by_cases h5 : k = l 5
    · subst k; simp [clearWordsStore, he 5 (by decide) (by decide)]
    by_cases h6 : k = l 6
    · subst k; simp [clearWordsStore, he 6 (by decide) (by decide)]
    by_cases h11 : k = l 11
    · subst k; simp [clearWordsStore, U]
    simp [clearWordsStore, U, T, setTwo, h5, h6, h11]
  rw [hCost, hStore] at hClear
  let next (sorted : Bool) : Program K Unit :=
    bind (if sorted then emitCostRow q else pure ()) (fun _ => clearWords [l 5, l 6])
  have hNext := bind_some (q := fun _ => clearWords [l 5, l 6]) hPrint hClear
  have hRun := bind_some (q := next) hCmp hNext
  refine hRun.mono ?_
  dsimp only [B, finishCostPairBound]
  omega

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
