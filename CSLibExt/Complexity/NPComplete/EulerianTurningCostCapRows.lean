/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostCapLabels
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostEdgeClearMachine
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostRailLoop
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostApexNumbering
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostRailRows
import Mathlib.Tactic.FinCases

/-!
# The canonical output-pair cap rows

The cap edges are the final edge block. Cap number `i` pairs output `2*i` with output `2*i+1`.
The machine writes their ordered endpoints with a unary-counted loop, preserving its initial
vertex base and restoring all workspace between edges.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- One cap's ordered endpoint pair. -/
def capRow (b i : ℕ) : ℕ × ℕ := (b + 2 * i, b + 2 * i + 1)

/-- The ordered list printed for the cap block. -/
def capRows (b n : ℕ) : List (ℕ × ℕ) := (List.range n).map (capRow b)

/-- Compute and print one cap edge, clearing its two computed labels. -/
noncomputable def emitCapRow (l : Fin 11 ↪ K) : Program K Unit :=
  bind (capLabels l) (fun _ => emitEdgeAndClear (ringEdgeRowIndices.trans l))

/-- The exact print and cleanup bound for a cap with generated label bound `N`. -/
theorem emitCapRow_run (l : Fin 11 ↪ K) (S : Store K) (b i N : ℕ)
    (hB : b + 2 * i + 1 ≤ N) (h₁ : S (l 1) = cnt true (i + 1))
    (h₂ : S (l 2) = cnt true b) (he : RailWorkspace l S) :
    Works (emitCapRow l) (2 * (N * (2 * N + 3) + 6 * N + 5) + 6 * N + 26) S
      (some ((), update S (l 10) ((delimit (bitEncode (capRow b i))).reverse ++ S (l 10)))) := by
  let a := b + 2 * i
  let c := b + 2 * i + 1
  let p := ringEdgeRowIndices.trans l
  let T := setTwo S (l 3) (l 4) (cnt true a) (cnt true c)
  let w := (delimit (bitEncode (capRow b i))).reverse ++ S (l 10)
  have ne {j k : Fin 11} (h : j ≠ k) : l j ≠ l k := fun e => h (l.injective e)
  have hl := capLabels_run l S b i h₁ h₂ (he 3 (by decide) (by decide))
    (he 4 (by decide) (by decide)) (he 5 (by decide) (by decide))
  have ht₀ : T (p 0) = cnt true a := by
    change T (l 3) = _
    simp [T, setTwo]
  have ht₁ : T (p 1) = cnt true c := update_self _ _ _
  have htWork (j : Fin 4) : T (edgeRowWork p j) = [] := by
    let k : Fin 11 := ⟨6 + j.val, by have := j.isLt; omega⟩
    have heq : edgeRowWork p j = l k := by fin_cases j <;> rfl
    have hn (i : Fin 11) (hi : i.val < 6) : k ≠ i := by
      intro h
      have hp := congrArg Fin.val h
      change 6 + j.val = i.val at hp
      omega
    rw [heq]
    simp only [T, setTwo, update_of_ne (ne (hn 3 (by decide))),
      update_of_ne (ne (hn 4 (by decide)))]
    exact he k (by dsimp [k]; omega) (by have := j.isLt; dsimp [k]; omega)
  have hr := emitEdgeAndClear_run p T a c N (by dsimp only [a]; omega) hB ht₀ ht₁ htWork
  have ht₁₀ : T (p 6) = S (l 10) := by
    change T (l 10) = _
    simp [T, setTwo]
  rw [ht₁₀] at hr
  have hStore : update (setTwo T (p 0) (p 1) [] []) (p 6) w = update S (l 10) w := by
    change update (setTwo T (l 3) (l 4) [] []) (l 10) w = update S (l 10) w
    funext k
    by_cases h3 : k = l 3
    · subst k; simp [setTwo, he 3 (by decide) (by decide)]
    by_cases h4 : k = l 4
    · subst k; simp [setTwo, he 4 (by decide) (by decide)]
    by_cases h10 : k = l 10
    · subst k; simp
    simp only [T, setTwo, update_of_ne h3, update_of_ne h4, update_of_ne h10]
  change Works (emitEdgeAndClear p) _ T
    (some ((), update (setTwo T (p 0) (p 1) [] []) (p 6) w)) at hr
  rw [hStore] at hr
  have h := bind_some (q := fun _ => emitEdgeAndClear p) hl hr
  refine h.mono ?_
  dsimp only [a, c]
  omega

/-- Iterate over the requested adjacent output pairs. -/
noncomputable def emitCapRows (l : Fin 11 ↪ K) : Program K Unit :=
  forUnary (l 0) (l 1) (emitCapRow l)

/-- The entire cap block is emitted in canonical order by a bounded actual machine run. -/
theorem emitCapRows_run (l : Fin 11 ↪ K) (S : Store K) (b n N : ℕ) (hb : b + 2 * n ≤ N)
    (h₀ : S (l 0) = cnt true n) (h₁ : S (l 1) = []) (h₂ : S (l 2) = cnt true b)
    (he : RailWorkspace l S) :
    Works (emitCapRows l) (n * (2 * (N * (2 * N + 3) + 6 * N + 5) + 6 * N + 27) + n + 2) S
      (some ((), update S (l 10) ((bitEncode (capRows b n)).reverse ++ S (l 10)))) := by
  let B := 2 * (N * (2 * N + 3) + 6 * N + 5) + 6 * N + 26
  let f (i : ℕ) := delimit (bitEncode (capRow b i))
  have ne {i j : Fin 11} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have hBody (i : ℕ) (hi : i < n) (T : Store K) (_ : T (l 0) = cnt true (n - 1 - i))
      (ht : T (l 1) = cnt true (i + 1))
      (hT : ∀ k, k ≠ l 0 → k ≠ l 1 → k ≠ l 10 → T k = S k) :
      Works (emitCapRow l) B T (some ((), update T (l 10) ((f i).reverse ++ T (l 10)))) := by
    have hbase := (hT _ (ne (by decide)) (ne (by decide)) (ne (by decide))).trans h₂
    have hwork : RailWorkspace l T := by
      intro j hj hk
      have d (i : Fin 11) (h : i.val < 3 ∨ 10 ≤ i.val) : j ≠ i := by
        intro eq
        have he := congrArg Fin.val eq
        omega
      exact (hT _ (ne (d 0 (by decide))) (ne (d 1 (by decide))) (ne (d 10 (by decide)))).trans
        (he j hj hk)
    exact emitCapRow_run l T b i N (by omega) ht hbase hwork
  have h := forUnary_emit_run (l 0) (l 1) (l 10) (ne (by decide)) (ne (by decide)) (ne (by decide))
    (emitCapRow l) n B S h₀ h₁ f hBody
  have hWord : unaryLoopWord f n = bitEncode (capRows b n) := by
    have hl (xs : List ℕ) : xs.flatMap f = bitEncode (xs.map (capRow b)) := by
      induction xs with
      | nil => rfl
      | cons a as ih =>
        change f a ++ as.flatMap f = f a ++ bitEncode (as.map (capRow b))
        rw [ih]
    exact hl (List.range n)
  rw [hWord] at h
  exact h

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula

variable {n : ℕ} (φ : TriangleFormula n)

/-- The row printed for a cap is the graph's actual ordered cap endpoint pair. -/
theorem printedCap_eq (i : Fin (φ.apexPorts.length / 2)) :
    φ.printedEdge (.inr (.inr (.inr (.inr i)))) = Machine.capRow φ.apexOutputBase i.val := by
  change ((φ.reductionVertices.numbering (.inr (.inr (.inr (φ.capFirst i))))).val,
    (φ.reductionVertices.numbering (.inr (.inr (.inr (φ.capSecond i))))).val) = _
  rw [φ.reductionOutput_numbering, φ.reductionOutput_numbering]
  unfold Machine.capRow capFirst capSecond
  congr 1

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula
