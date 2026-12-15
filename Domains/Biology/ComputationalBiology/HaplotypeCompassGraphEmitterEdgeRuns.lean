/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphEmitterVertexRuns

/-! # Physical edge-input parsing

The two unary endpoints are read on their actual input and counter stacks. Endpoint bounds
and loop detection remain separate comparison phases; no malformed word emits output early.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget.EmitMwer

open Turing Function MetaMathlibExt.TM2Program Cslib.Complexity.Karp

/-- Consuming a true first-endpoint bit updates its unary and triple-base counters. -/
def edgeReadTrue (S : ∀ k, List (Γ k)) : ∀ k, List (Γ k) :=
  update (update (update S .X (S .X).tail) .U (true :: S .U))
    .Ub (true :: true :: true :: S .Ub)

/-- Consuming a true second-endpoint bit updates its unary and triple-base counters. -/
def secondReadTrue (S : ∀ k, List (Γ k)) : ∀ k, List (Γ k) :=
  update (update (update S .X (S .X).tail) .V (true :: S .V))
    .Vbe (true :: true :: true :: S .Vbe)

-- Empty input finishes only at a first-endpoint boundary; incomplete endpoints reject.
theorem run_edgeRead_empty (first v : Bool) (S : ∀ k, List (Γ k)) (hx : S .X = []) :
    Run prog 1 ⟨some (.edgeRead first), v, S⟩
      ⟨some (if first then .finishBudget else .done), true, S⟩ := by
  apply Run.single
  simp [prog, readBit, go, TM2.stepAux, hx]

theorem run_edgeRead_true (first v : Bool) (xs : List Bool) (S : ∀ k, List (Γ k))
    (hx : S .X = inputBits (true :: xs)) :
    Run prog 1 ⟨some (.edgeRead first), v, S⟩
      ⟨some (.edgeRead false), true, edgeReadTrue S⟩ := by
  apply Run.single
  simp [prog, readBit, go, edgeReadTrue, inputBits, EmitSS.isT, TM2.stepAux, hx]

theorem run_edgeRead_false (first v : Bool) (xs : List Bool) (S : ∀ k, List (Γ k))
    (hx : S .X = inputBits (false :: xs)) :
    Run prog 1 ⟨some (.edgeRead first), v, S⟩
      ⟨some .secondRead, false, update S .X (inputBits xs)⟩ := by
  apply Run.single
  simp [prog, readBit, go, inputBits, EmitSS.isT, TM2.stepAux, hx]

theorem run_secondRead_empty (v : Bool) (S : ∀ k, List (Γ k)) (hx : S .X = []) :
    Run prog 1 ⟨some .secondRead, v, S⟩ ⟨some .done, true, S⟩ := by
  apply Run.single
  simp [prog, readBit, go, TM2.stepAux, hx]

theorem run_secondRead_true (v : Bool) (xs : List Bool) (S : ∀ k, List (Γ k))
    (hx : S .X = inputBits (true :: xs)) :
    Run prog 1 ⟨some .secondRead, v, S⟩
      ⟨some .secondRead, true, secondReadTrue S⟩ := by
  apply Run.single
  simp [prog, readBit, go, secondReadTrue, inputBits, EmitSS.isT, TM2.stepAux, hx]

theorem run_secondRead_false (v : Bool) (xs : List Bool) (S : ∀ k, List (Γ k))
    (hx : S .X = inputBits (false :: xs)) :
    Run prog 1 ⟨some .secondRead, v, S⟩
      ⟨some (.compare .firstBound), false, update S .X (inputBits xs)⟩ := by
  apply Run.single
  simp [prog, readBit, go, inputBits, EmitSS.isT, TM2.stepAux, hx]

-- Reading first-endpoint true bits advances only its two physical counters and input.
private theorem edgeReadTrue_state (n budget u v : ℕ) (xs z : List Bool) :
    edgeReadTrue (edgeState n budget u v (true :: xs) z) =
      edgeState n budget (u + 1) v xs z := by
  funext k
  cases k <;> simp [edgeReadTrue, edgeState, inputBits, cnt, List.replicate_succ, Nat.mul_add]

private theorem secondReadTrue_state (n budget u v : ℕ) (xs z : List Bool) :
    secondReadTrue (edgeState n budget u v (true :: xs) z) =
      edgeState n budget u (v + 1) xs z := by
  funext k
  cases k <;> simp [secondReadTrue, edgeState, inputBits, cnt, List.replicate_succ, Nat.mul_add]

-- All true bits of a first endpoint are consumed, even if its delimiter is missing.
theorem run_edgeRead_prefix (n budget u v count : ℕ) (xs z : List Bool) (first flag : Bool) :
    Run prog count ⟨some (.edgeRead first), flag,
        edgeState n budget u v (cnt true count ++ xs) z⟩
      ⟨some (.edgeRead (if count = 0 then first else false)),
        if count = 0 then flag else true, edgeState n budget (u + count) v xs z⟩ := by
  induction count generalizing u first flag with
  | zero => simpa only [cnt_zero, List.nil_append, Nat.add_zero, ite_true] using
      (Run.zero (M := prog) ⟨some (.edgeRead first), flag, edgeState n budget u v xs z⟩)
  | succ count ih =>
    have r0 := run_edgeRead_true first flag (cnt true count ++ xs)
      (edgeState n budget u v (true :: (cnt true count ++ xs)) z) rfl
    rw [edgeReadTrue_state] at r0
    have r1 := ih (u + 1) false true
    have rr := r0.trans r1
    convert rr using 1 <;> simp [cnt_succ, Nat.add_comm, Nat.add_left_comm]

-- The second endpoint has the same exact physical prefix run, on its own counters.
theorem run_secondRead_prefix (n budget u v count : ℕ) (xs z : List Bool) (flag : Bool) :
    Run prog count ⟨some .secondRead, flag,
        edgeState n budget u v (cnt true count ++ xs) z⟩
      ⟨some .secondRead, if count = 0 then flag else true,
        edgeState n budget u (v + count) xs z⟩ := by
  induction count generalizing v flag with
  | zero => simpa only [cnt_zero, List.nil_append, Nat.add_zero, ite_true] using
      (Run.zero (M := prog) ⟨some .secondRead, flag, edgeState n budget u v xs z⟩)
  | succ count ih =>
    have r0 := run_secondRead_true flag (cnt true count ++ xs)
      (edgeState n budget u v (true :: (cnt true count ++ xs)) z) rfl
    rw [secondReadTrue_state] at r0
    have r1 := ih (v + 1) true
    have rr := r0.trans r1
    convert rr using 1 <;> simp [cnt_succ, Nat.add_comm, Nat.add_left_comm]

-- A fixed edge fragment prints its exact constraint after valid endpoint checks.
theorem run_edge_fragment (n budget u v : ℕ) (hu : u < n) (hv : v < n) (j : Fin 9)
    (xs z : List Bool) (flag : Bool) :
    RunLe prog (54 * n + 50)
      ⟨some (.prepare (.edge j) .left .copy), flag, edgeState n budget u v xs z⟩
      ⟨some (afterPattern (.edge j)), false, update (edgeState n budget u v xs z) .Z
        ((EmitRow.rowChunk (3 * n + 1)
          ((Pattern.edge j).constraint (edgeBase u v))).reverse ++ z)⟩ := by
  let S := edgeState n budget u v xs z
  let nl := edgeBase u v ((Pattern.edge j).endpoint .left).origin
  let nr := edgeBase u v ((Pattern.edge j).endpoint .right).origin
  have hol : S ((Pattern.edge j).endpoint .left).origin.key =
      cnt ((Pattern.edge j).endpoint .left).origin.unit nl := by
    fin_cases j <;> simp [S, nl, edgeBase, Pattern.endpoint, Origin.key, Origin.unit, edgeState]
  have hor : S ((Pattern.edge j).endpoint .right).origin.key =
      cnt ((Pattern.edge j).endpoint .right).origin.unit nr := by
    fin_cases j <;> simp [S, nr, edgeBase, Pattern.endpoint, Origin.key, Origin.unit, edgeState]
  have hr := run_pattern (.edge j) (3 * n + 1) nl nr flag S hol hor
    (by simp [S, edgeState]) (by simp [S, edgeState]) (by simp [S, edgeState])
    (by simp [S, edgeState]) (by simp [S, edgeState]) (by simp [S, edgeState])
    (by simp [S, edgeState])
  have hnl : nl ≤ 3 * u := by fin_cases j <;> simp [nl, edgeBase, Pattern.endpoint]
  have hnr : nr ≤ 3 * max u v := by
    fin_cases j <;> simp [nr, edgeBase, Pattern.endpoint]
  have hmax : max u v < n := max_lt hu hv
  have hleft := ((Pattern.edge j).endpoint .left).offset.isLt
  have hright := ((Pattern.edge j).endpoint .right).offset.isLt
  have hb : 2 * nl + 2 * nr + 4 * (nl + ((Pattern.edge j).endpoint .left).offset.val) +
      4 * (nr + ((Pattern.edge j).endpoint .right).offset.val) + 6 * (3 * n + 1) + 20 ≤
      54 * n + 50 := by omega
  have hz : S .Z = z := by simp [S, edgeState]
  rw [hz] at hr
  exact hr.mono hb

private theorem edgeState_output (n budget u v : ℕ) (xs z out : List Bool) :
    update (edgeState n budget u v xs z) .Z out = edgeState n budget u v xs out := by
  funext k
  cases k <;> simp [edgeState]

/-- The remaining fixed edge fragments, using only bounded indices in the run theorem. -/
def edgeTailChunks (n u v : ℕ) : ℕ → ℕ → List Bool
  | _, 0 => []
  | j, k + 1 => EmitRow.rowChunk (3 * n + 1)
      ((Pattern.edge ⟨min j 8, by omega⟩).constraint (edgeBase u v)) ++
        edgeTailChunks n u v (j + 1) k

-- Every remaining edge fragment runs in its actual fixed table order.
theorem run_edge_tail (n budget u v : ℕ) (hu : u < n) (hv : v < n) (k : ℕ) :
    ∀ (j : Fin 9), j.val + k + 1 = 9 → ∀ (xs z : List Bool) (flag : Bool),
      RunLe prog ((k + 1) * (54 * n + 50))
        ⟨some (.prepare (.edge j) .left .copy), flag, edgeState n budget u v xs z⟩
        ⟨some (.clearEdge 0), false,
          edgeState n budget u v xs ((edgeTailChunks n u v j.val (k + 1)).reverse ++ z)⟩ := by
  induction k with
  | zero =>
    intro j hj xs z flag
    have hjval : j.val = 8 := by omega
    have hjfin : j = 8 := Fin.ext hjval
    subst j
    have hr := run_edge_fragment n budget u v hu hv 8 xs z flag
    rw [edgeState_output] at hr
    simpa [afterPattern, Pattern.next, edgeTailChunks] using hr
  | succ k ih =>
    intro j hj xs z flag
    have hnext : j.val + 1 < 9 := by omega
    let j1 : Fin 9 := ⟨j.val + 1, hnext⟩
    let chunk := EmitRow.rowChunk (3 * n + 1) ((Pattern.edge j).constraint (edgeBase u v))
    have r0 := run_edge_fragment n budget u v hu hv j xs z flag
    rw [edgeState_output] at r0
    have hl : afterPattern (.edge j) = .prepare (.edge j1) .left .copy := by
      simp [afterPattern, Pattern.next, hnext, j1]
    rw [hl] at r0
    have r1 := ih j1 (by dsimp [j1]; omega) xs (chunk.reverse ++ z) false
    have total := r0.trans r1
    have hjmin : min j.val 8 = j.val := by omega
    have hfin : (⟨min j.val 8, by omega⟩ : Fin 9) = j := Fin.ext hjmin
    have hb : (54 * n + 50) + (k + 1) * (54 * n + 50) =
        (k + 1 + 1) * (54 * n + 50) := by
      simp only [Nat.add_mul, Nat.one_mul]
      omega
    rw [hb] at total
    simpa [edgeTailChunks, hfin, j1, chunk, List.reverse_append, List.append_assoc] using total

-- Clearing one physical edge counter has a linear actual run and a fixed continuation.
theorem run_clearEdge_counter (j : Fin 4) (unit : Γ (edgeKey j)) (m : ℕ) (flag : Bool)
    (S : ∀ k, List (Γ k)) (hS : S (edgeKey j) = cnt unit m) :
    Run prog (m + 1) ⟨some (.clearEdge j), flag, S⟩
      ⟨some (if hj : j.val + 1 < 4 then .clearEdge ⟨j.val + 1, hj⟩ else .edgeRead true),
        false, update S (edgeKey j) []⟩ := by
  have hp : prog (.clearEdge j) = xfer (edgeKey j) [] (.clearEdge j)
      (if hj : j.val + 1 < 4 then .clearEdge ⟨j.val + 1, hj⟩ else .edgeRead true) := rfl
  have hr := xfer_run hp (by simp) (by simp) unit m flag S hS
  have he : addU ([] : List (Σ k, Γ k)) m (update S (edgeKey j) []) =
      update S (edgeKey j) [] := by
    funext k
    simp [addU]
  rw [he] at hr
  exact hr

-- All four endpoint/base counters clear before the next edge is read.
theorem run_clearEdge (n budget u v : ℕ) (xs z : List Bool) (flag : Bool) :
    RunLe prog (4 * u + 4 * v + 4)
      ⟨some (.clearEdge 0), flag, edgeState n budget u v xs z⟩
      ⟨some (.edgeRead true), false, edgeState n budget 0 0 xs z⟩ := by
  let S := edgeState n budget u v xs z
  let S0 := update S .U []
  let S1 := update S0 .Ub []
  let S2 := update S1 .V []
  have r0 := run_clearEdge_counter 0 true u flag S rfl
  have r1 := run_clearEdge_counter 1 true (3 * u) false S0 rfl
  have r2 := run_clearEdge_counter 2 true v false S1 rfl
  have r3 := run_clearEdge_counter 3 true (3 * v) false S2 rfl
  have total := ((r0.trans r1).trans r2).trans r3
  have he : update S2 .Vbe [] = edgeState n budget 0 0 xs z := by
    funext k
    cases k <;> simp [S2, S1, S0, S, edgeState]
  change Run prog _ ⟨some (.clearEdge 0), flag, S⟩
    ⟨some (.edgeRead true), false, update S2 .Vbe []⟩ at total
  rw [he] at total
  exact total.le (by omega)

-- The fixed edge fragment table equals the pure gadget's ordered canonical chunks.
theorem edgeTailChunks_nine (n u v : ℕ) :
    edgeTailChunks n u v 0 9 = (edgeConstraints (u, v)).flatMap (EmitRow.rowChunk (3 * n + 1)) := by
  simp [edgeTailChunks, edgeConstraints, Pattern.constraint, Pattern.endpoint, Pattern.same,
    edgeBase, site]

-- All nine fragments and all four physical endpoint counters complete before the next edge.
theorem run_edge_rows (n budget u v : ℕ) (hu : u < n) (hv : v < n)
    (xs z : List Bool) (flag : Bool) :
    RunLe prog (9 * (54 * n + 50) + 4 * u + 4 * v + 4)
      ⟨some (.prepare (.edge 0) .left .copy), flag, edgeState n budget u v xs z⟩
      ⟨some (.edgeRead true), false, edgeState n budget 0 0 xs
        (((edgeConstraints (u, v)).flatMap (EmitRow.rowChunk (3 * n + 1))).reverse ++ z)⟩ := by
  have r0 := run_edge_tail n budget u v hu hv 8 0 (by decide) xs z flag
  change RunLe prog (9 * (54 * n + 50)) _
    ⟨some (.clearEdge 0), false, edgeState n budget u v xs
      ((edgeTailChunks n u v 0 9).reverse ++ z)⟩ at r0
  rw [edgeTailChunks_nine] at r0
  have r1 := run_clearEdge n budget u v xs
    (((edgeConstraints (u, v)).flatMap (EmitRow.rowChunk (3 * n + 1))).reverse ++ z) false
  exact (r0.trans r1).mono (by omega)

private theorem edgeState_input (n budget u v : ℕ) (xs ys z : List Bool) :
    update (edgeState n budget u v ys z) .X (inputBits xs) =
      edgeState n budget u v xs z := by
  funext k
  cases k <;> simp [edgeState]

-- A complete canonical pair of unary endpoints reaches the first bound check.
theorem run_read_edge (n budget u v : ℕ) (xs z : List Bool) (flag : Bool) :
    Run prog (u + v + 2)
      ⟨some (.edgeRead true), flag,
        edgeState n budget 0 0 (cnt true u ++ false :: (cnt true v ++ false :: xs)) z⟩
      ⟨some (.compare .firstBound), false, edgeState n budget u v xs z⟩ := by
  have r0 := run_edgeRead_prefix n budget 0 0 u (false :: (cnt true v ++ false :: xs)) z true flag
  simp only [Nat.zero_add] at r0
  have r1 := run_edgeRead_false (if u = 0 then true else false)
    (if u = 0 then flag else true) (cnt true v ++ false :: xs)
    (edgeState n budget u 0 (false :: (cnt true v ++ false :: xs)) z) rfl
  rw [edgeState_input] at r1
  have r2 := run_secondRead_prefix n budget u 0 v (false :: xs) z false
  simp only [Nat.zero_add] at r2
  have r3 := run_secondRead_false (if v = 0 then false else true) xs
    (edgeState n budget u v (false :: xs) z) rfl
  rw [edgeState_input] at r3
  have rr := ((r0.trans r1).trans r2).trans r3
  convert rr using 1; omega

-- Accepted endpoint comparisons preserve every stack and expose the separate loop result.
theorem run_bound_checks (n budget u v : ℕ) (hu : u < n) (hv : v < n)
    (xs z : List Bool) (flag : Bool) :
    RunLe prog (9 * n + 12) ⟨some (.compare .firstBound), flag, edgeState n budget u v xs z⟩
      ⟨some (afterComparison .loop (compare u v)), false, edgeState n budget u v xs z⟩ := by
  let S := edgeState n budget u v xs z
  have r0 := run_compare .firstBound u n flag S rfl rfl rfl rfl
  have r1 := run_compare .secondBound v n false S rfl rfl rfl rfl
  have r2 := run_compare .loop u v false S rfl rfl rfl rfl
  rw [Nat.compare_eq_lt.2 hu] at r0
  rw [Nat.compare_eq_lt.2 hv] at r1
  have total := (r0.trans r1).trans r2
  have hm0 := Nat.min_le_right u n
  have hm1 := Nat.min_le_right v n
  have hm2 := Nat.min_le_left u v
  exact total.le (by split_ifs <;> omega)

end Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget.EmitMwer
