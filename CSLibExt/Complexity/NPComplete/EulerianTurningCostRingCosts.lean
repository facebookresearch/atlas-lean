/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostGeometryCosts
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostCostPosition
public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryEmitLoop
import Mathlib.Tactic.FinCases

/-!
# Emitting the ordered cost rows for one ring

The unary ring-size loop visits each junction in order. The two shifted counters select
its actual predecessor edge group, including the wrap at zero. Each local block restores
scratch and leaves the following junction's inputs available.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

-- All scratch cleared after the emission of each junction.
abbrev RingCostScratch (i : Fin 19) :=
  i.val < 4 ∨ (5 ≤ i.val ∧ i.val < 11) ∨ i = 15 ∨ i = 16

-- The ring offsets and size stay fixed throughout the junction loop.
structure RingCostReady (l : Fin 19 ↪ K) (S : Store K) (vb eb m : ℕ) : Prop where
  vertexBase : S (l 12) = cnt true vb
  edgeBase : S (l 13) = cnt true eb
  sizeWord : S (l 14) = cnt true m
  oneWord : S (l 4) = cnt true 1
  scratch : ∀ i : Fin 19, RingCostScratch i → S (l i) = []

-- Locally numbered costs for each junction of the ring.
def costPositionRows (vb eb m i : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  localCostRows (vb + i) (costPortBases eb m i (costPredecessor m i))

-- Visit junctions in numerical order, each with its own ordered port pairs.
def ringCostRows (vb eb m : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (List.range m).flatMap (costPositionRows vb eb m)

-- The local emitter uses the first seventeen registers.
def costPositionGeometry (l : Fin 19 ↪ K) : Fin 17 ↪ K :=
  (Fin.castLEEmb (by decide : 17 ≤ 19)).trans l

-- Load the junction index, print its entire cost block, and reclaim the two indices.
noncomputable def emitCostsAtPosition (l : Fin 19 ↪ K) : Program K Unit :=
  bind (loadCostPosition l) fun _ =>
    bind (emitGeometryCosts (costPositionGeometry l)) (fun _ => clearWords [l 15, l 16])

-- A uniform bound includes every step of the position calculation and cleanup.
def costPositionBound (N : ℕ) : ℕ := geometryCostsBound N + 6 * N + 14

-- After the current position, only the cost accumulator changes.
theorem emitCostsAtPosition_run (l : Fin 19 ↪ K) (S : Store K) (vb eb m i N : ℕ)
    (hr : RingCostReady l S vb eb m) (hv : vb ≤ N) (he : eb ≤ N) (hm : m ≤ N) (hi : i ≤ N)
    (hd : S (l 18) = cnt true (i + 1)) :
    Works (emitCostsAtPosition l) (costPositionBound N) S
      (some ((), update S (l 11) ((bitEncode (costPositionRows vb eb m i)).reverse ++
        S (l 11)))) := by
  let p := costPositionGeometry l
  let u := costPredecessor m i
  let g := costGeometryWords vb eb m i u
  let T := setTwo S (l 15) (l 16) (cnt true i) (cnt true u)
  let w := (bitEncode (costPositionRows vb eb m i)).reverse ++ S (l 11)
  let U := update T (l 11) w
  have ne {a b : Fin 19} (h : a ≠ b) : l a ≠ l b := fun e => h (l.injective e)
  have hLoad := loadCostPosition_run l S m i N hm hi hr.sizeWord hd
    (hr.scratch 15 (by decide)) (hr.scratch 16 (by decide)) (hr.scratch 7 (by decide))
  have hu : u ≤ N := by
    dsimp only [u, costPredecessor]
    split <;> omega
  have hg (j : Fin 5) : g j ≤ N := by
    fin_cases j
    · exact hv
    · exact he
    · exact hm
    · exact hi
    · exact hu
  have ht (j : Fin 19) (h15 : j ≠ 15) (h16 : j ≠ 16) : T (l j) = S (l j) := by
    simp only [T, setTwo, update_of_ne (ne h15), update_of_ne (ne h16)]
  have hWord (j : Fin 5) : T (p (costOperandRegister j)) = cnt true (g j) := by
    fin_cases j
    · exact (ht 12 (by decide) (by decide)).trans hr.vertexBase
    · exact (ht 13 (by decide) (by decide)).trans hr.edgeBase
    · exact (ht 14 (by decide) (by decide)).trans hr.sizeWord
    · change T (l 15) = _
      simp [T, setTwo, g, costGeometryWords]
    · exact update_self _ _ _
  have hEmpty (j : Fin 17) (hj : j.val < 4 ∨ (5 ≤ j.val ∧ j.val < 11)) : T (p j) = [] := by
    let k := Fin.castLE (by decide : 17 ≤ 19) j
    have hbelow : k.val < 11 := by change j.val < 11; omega
    have hne (t : Fin 19) (h : 11 ≤ t.val) : k ≠ t := fun e => by
      have hv := congrArg Fin.val e
      omega
    exact (ht k (hne 15 (by decide)) (hne 16 (by decide))).trans
      (hr.scratch k (hj.elim Or.inl (fun h => Or.inr (Or.inl h))))
  have hPrint := emitGeometryCosts_run p T g N hg hWord
    ((ht 4 (by decide) (by decide)).trans hr.oneWord) hEmpty
  dsimp only at hPrint
  have hBases : (fun j : Fin 3 => costGeometryValue g ⟨j.val + 1, by have := j.isLt; omega⟩) =
      costPortBases eb m i u := by
    funext j
    fin_cases j <;> rfl
  have hOut : T (p 11) = S (l 11) := ht 11 (by decide) (by decide)
  rw [hOut, hBases] at hPrint
  have hClear := clearWords_run [l 15, l 16] U
  have hT15 : T (l 15) = cnt true i := by simp [T, setTwo]
  have hU15 : U (l 15) = cnt true i :=
    (update_of_ne (ne (by decide)) _ _).trans hT15
  have hU16 : U (l 16) = cnt true u :=
    (update_of_ne (ne (by decide)) _ _).trans (update_self _ _ _)
  have hCost : clearWordsBound [l 15, l 16] U = i + u + 3 := by
    simp [clearWordsBound, hU15, hU16, cnt]
    omega
  have hRestore : clearWordsStore [l 15, l 16] U = update S (l 11) w := by
    funext k
    by_cases h15 : k = l 15
    · subst k; simp [clearWordsStore, hr.scratch 15 (by decide)]
    by_cases h16 : k = l 16
    · subst k; simp [clearWordsStore, hr.scratch 16 (by decide)]
    by_cases h11 : k = l 11
    · subst k; simp [clearWordsStore, U]
    simp [clearWordsStore, U, T, setTwo, h15, h16, h11]
  rw [hCost, hRestore] at hClear
  have hRun := bind_some (q := fun _ => bind (emitGeometryCosts p)
    (fun _ => clearWords [l 15, l 16])) hLoad
    (bind_some (q := fun _ => clearWords [l 15, l 16]) hPrint hClear)
  exact hRun.mono (by dsimp only [costPositionBound]; omega)

-- The ring traversal uses a copy of the size at slot 17, with slot 18 as its done counter.
noncomputable def emitRingCosts (l : Fin 19 ↪ K) : Program K Unit :=
  forUnary (l 17) (l 18) (emitCostsAtPosition l)

-- Cost-list encoding preserves concatenation, including for the accumulated ring blocks.
theorem encodeCostRows_append (as bs : List (ℕ × ℕ × ℕ × ℕ × ℕ)) :
    bitEncode (as ++ bs) = bitEncode as ++ bitEncode bs := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    change delimit (bitEncode a) ++ bitEncode (as ++ bs) =
      (delimit (bitEncode a) ++ bitEncode as) ++ bitEncode bs
    rw [ih, List.append_assoc]

-- The full ring pass writes the exact local blocks and restores the size copy and loop scratch.
theorem emitRingCosts_run (l : Fin 19 ↪ K) (S : Store K) (vb eb m N : ℕ)
    (hr : RingCostReady l S vb eb m) (hv : vb ≤ N) (he : eb ≤ N) (hm : m ≤ N)
    (h17 : S (l 17) = cnt true m) (h18 : S (l 18) = []) :
    Works (emitRingCosts l) (m * (costPositionBound N + 1) + m + 2) S
      (some ((), update S (l 11) ((bitEncode (ringCostRows vb eb m)).reverse ++ S (l 11)))) := by
  have ne {a b : Fin 19} (h : a ≠ b) : l a ≠ l b := fun e => h (l.injective e)
  let frag (i : ℕ) := bitEncode (costPositionRows vb eb m i)
  have hBody (i : ℕ) (hi : i < m) (T : Store K) (_ : T (l 17) = cnt true (m - 1 - i))
      (hd : T (l 18) = cnt true (i + 1))
      (hf : ∀ k, k ≠ l 17 → k ≠ l 18 → k ≠ l 11 → T k = S k) :
      Works (emitCostsAtPosition l) (costPositionBound N) T
        (some ((), update T (l 11) ((frag i).reverse ++ T (l 11)))) := by
    have hR : RingCostReady l T vb eb m := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact (hf _ (ne (by decide)) (ne (by decide)) (ne (by decide))).trans hr.vertexBase
      · exact (hf _ (ne (by decide)) (ne (by decide)) (ne (by decide))).trans hr.edgeBase
      · exact (hf _ (ne (by decide)) (ne (by decide)) (ne (by decide))).trans hr.sizeWord
      · exact (hf _ (ne (by decide)) (ne (by decide)) (ne (by decide))).trans hr.oneWord
      · intro j hj
        have h : ∀ j : Fin 19, RingCostScratch j → j ≠ 17 ∧ j ≠ 18 ∧ j ≠ 11 := by decide
        obtain ⟨h₁, h₂, h₃⟩ := h j hj
        exact (hf _ (ne h₁) (ne h₂) (ne h₃)).trans (hr.scratch j hj)
    exact emitCostsAtPosition_run l T vb eb m i N hR hv he hm (by omega) hd
  have h := forUnary_emit_run (l 17) (l 18) (l 11) (ne (by decide)) (ne (by decide))
    (ne (by decide)) (emitCostsAtPosition l) m (costPositionBound N) S h17 h18 frag hBody
  have hWord : unaryLoopWord frag m = bitEncode (ringCostRows vb eb m) := by
    have hEncode (xs : List ℕ) : xs.flatMap frag =
        bitEncode (xs.flatMap (costPositionRows vb eb m)) := by
      induction xs with
      | nil => rfl
      | cons i xs ih => simp only [List.flatMap_cons, encodeCostRows_append, ih, frag]
    exact hEncode (List.range m)
  rw [hWord] at h
  exact h

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
