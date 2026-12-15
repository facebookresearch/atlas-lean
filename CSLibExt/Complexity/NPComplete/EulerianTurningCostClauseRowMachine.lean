/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostEdgeRowMachine
import Mathlib.Tactic.FinCases

/-!
# Printing the three edges of a triangle from its six terminal labels

The label slots are the incoming and outgoing labels of each corner, in corner order.
Print `(out0,in1)`, then `(out1,in2)` and `(out2,in0)`. These are the ordered endpoints of
`clauseConnections`, preserving clause and corner order even for repeated clauses.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function Computability MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- The outgoing label's slot in the six-element input layout. -/
def outgoingField (i : Fin 3) : Fin 6 := ⟨2 * i.val + 1, by have := i.isLt; omega⟩

/-- The next corner's incoming label's slot in the six-element input layout. -/
def nextIncomingField (i : Fin 3) : Fin 6 :=
  ⟨2 * ((i.val + 1) % 3), by have := Nat.mod_lt (i.val + 1) (by decide : 0 < 3); omega⟩

/-- The fixed print order of a single triangle's edges. -/
def clauseEdgeRows (zs : Fin 6 → ℕ) : List (ℕ × ℕ) :=
  (List.finRange 3).map fun i => (zs (outgoingField i), zs (nextIncomingField i))

/-- Map a single row's two inputs to its prescribed corners, sharing the print workspace. -/
def clauseEdgeRowIndices (i : Fin 3) : Fin 7 ↪ Fin 11 where
  toFun j := match j.val with
    | 0 => (outgoingField i).castLE (by decide)
    | 1 => (nextIncomingField i).castLE (by decide)
    | _ => ⟨j.val + 4, by have := j.isLt; omega⟩
  inj' := by fin_cases i <;> decide

/-- The machine prints the three rows in their canonical order, without touching the labels. -/
noncomputable def emitClauseRows (l : Fin 11 ↪ K) : Program K Unit :=
  bind (emitEdgeRow ((clauseEdgeRowIndices 0).trans l)) fun _ =>
    bind (emitEdgeRow ((clauseEdgeRowIndices 1).trans l)) fun _ =>
      emitEdgeRow ((clauseEdgeRowIndices 2).trans l)

/-- The exact three-row bound and store contract for generated unary endpoint labels. -/
theorem emitClauseRows_run (l : Fin 11 ↪ K) (S : Store K) (zs : Fin 6 → ℕ) (N : ℕ)
    (hN : ∀ i, zs i ≤ N) (hz : ∀ i, S (l (i.castLE (by decide))) = cnt true (zs i))
    (he : ∀ i : Fin 11, 6 ≤ i.val → i.val < 10 → S (l i) = []) :
    Works (emitClauseRows l) (3 * (2 * (N * (2 * N + 3) + 6 * N + 5) + 3)) S
      (some ((), update S (l 10) ((bitEncode (clauseEdgeRows zs)).reverse ++ S (l 10)))) := by
  let B := 2 * (N * (2 * N + 3) + 6 * N + 5) + 3
  let row (i : Fin 3) := (zs (outgoingField i), zs (nextIncomingField i))
  let w (i : Fin 3) := (delimit (bitEncode (row i))).reverse
  let T := update S (l 10) (w 0 ++ S (l 10))
  let U := update T (l 10) (w 1 ++ T (l 10))
  have ne {i j : Fin 11} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have hr (i : Fin 3) (Q : Store K) (hQ : ∀ k, k ≠ l 10 → Q k = S k) :
      Works (emitEdgeRow ((clauseEdgeRowIndices i).trans l)) B Q
        (some ((), update Q (l 10) (w i ++ Q (l 10)))) := by
    let p := (clauseEdgeRowIndices i).trans l
    have d (j : Fin 6) : l (j.castLE (by decide)) ≠ l 10 := ne (fun h => by
      have hval := congrArg (fun k : Fin 11 => k.val) h
      have hlt := j.isLt
      change j.val = 10 at hval
      omega)
    have hL : Q (p 0) = cnt true (row i).1 := (hQ _ (d (outgoingField i))).trans (hz _)
    have hR : Q (p 1) = cnt true (row i).2 := (hQ _ (d (nextIncomingField i))).trans (hz _)
    have hW (j : Fin 4) : Q (edgeRowWork p j) = [] := by
      let k : Fin 11 := ⟨6 + j.val, by have := j.isLt; omega⟩
      have heq : edgeRowWork p j = l k := by fin_cases j <;> rfl
      have hn : k ≠ 10 := by
        intro e
        have h := congrArg Fin.val e
        change 6 + j.val = 10 at h
        have := j.isLt
        omega
      rw [heq, hQ _ (ne hn)]
      exact he k (by dsimp [k]; omega) (by have := j.isLt; dsimp [k]; omega)
    exact emitEdgeRow_run p Q (row i).1 (row i).2 N (hN _) (hN _) hL hR hW
  have h0 := hr 0 S (fun _ _ => rfl)
  have h1 := hr 1 T (fun _ hk => update_of_ne hk _ _)
  have h2 := hr 2 U (fun _ hk => (update_of_ne hk _ _).trans (update_of_ne hk _ _))
  have hV : update U (l 10) (w 2 ++ U (l 10)) =
      update S (l 10) ((bitEncode (clauseEdgeRows zs)).reverse ++ S (l 10)) := by
    have ht : T (l 10) = w 0 ++ S (l 10) := update_self _ _ _
    have hu : U (l 10) = w 1 ++ T (l 10) := update_self _ _ _
    rw [hu, ht]
    have hs : bitEncode (clauseEdgeRows zs) =
        delimit (bitEncode (row 0)) ++
          (delimit (bitEncode (row 1)) ++ delimit (bitEncode (row 2))) := by
      change bitEncode [row 0, row 1, row 2] = _
      change delimit (bitEncode (row 0)) ++
        (delimit (bitEncode (row 1)) ++ (delimit (bitEncode (row 2)) ++ [])) = _
      rw [List.append_nil]
    simp only [U, T, update_idem, hs, List.reverse_append, w, List.append_assoc]
  rw [hV] at h2
  have h := bind_some (q := fun _ => bind (emitEdgeRow ((clauseEdgeRowIndices 1).trans l))
    (fun _ => emitEdgeRow ((clauseEdgeRowIndices 2).trans l))) h0
    (bind_some (q := fun _ => emitEdgeRow ((clauseEdgeRowIndices 2).trans l)) h1 h2)
  refine h.mono ?_
  change B + (B + B) ≤ 3 * B
  omega

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
