/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphEmitterStates

/-! # Vertex-loop execution

The remaining vertex counter decreases once per vertex. Fixed fragment tables preserve
input and origin counters and build the reverse canonical row accumulator.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget.EmitMwer

open Turing Function MetaMathlibExt.TM2Program

-- At the completed vertex state, the empty remaining counter enters edge parsing.
theorem run_vertex_exit (n : ℕ) (xs : List Bool) (z : List Bool) (v : Bool) :
    Run prog 1 ⟨some .vertexLoop, v, vertexState n n xs z⟩
      ⟨some (.edgeRead true), false, vertexState n n xs z⟩ :=
  decr_run_zero rfl v (by simp [vertexState])

-- An unfinished vertex consumes one physical unit and begins its first fragment pattern.
theorem run_vertex_enter (n i : ℕ) (hi : i < n) (xs : List Bool) (z : List Bool) (v : Bool) :
    Run prog 1 ⟨some .vertexLoop, v, vertexState n i xs z⟩
      ⟨some (.prepare (.vertex 0) .left .copy), true,
        update (vertexState n i xs z) .Nr (cnt true (n - (i + 1)))⟩ := by
  apply decr_run_pos rfl v
  change cnt true (n - i) = true :: cnt true (n - (i + 1))
  have he : n - i = n - (i + 1) + 1 := by omega
  rw [he, cnt_succ]

-- Advancing the vertex base is a fixed three-unit statement, with no dynamic control label.
theorem run_vertex_next (n i : ℕ) (xs : List Bool) (z : List Bool) :
    Run prog 1 ⟨some .vertexNext, false,
        update (vertexState n i xs z) .Nr (cnt true (n - (i + 1)))⟩
      ⟨some .vertexLoop, false, vertexState n (i + 1) xs z⟩ := by
  apply Run.single
  have hs : update (update (vertexState n i xs z) .Nr (cnt true (n - (i + 1))))
      .Vb (true :: true :: true :: vertexState n i xs z .Vb) = vertexState n (i + 1) xs z := by
    funext k
    cases k <;> simp [vertexState, cnt, Nat.mul_add, List.replicate_succ]
  simpa only [prog, go, TM2.stepAux, update_self, update_idem,
    update_of_ne (by decide : K.Vb ≠ K.Nr)] using
    congrArg (fun st => (⟨some .vertexLoop, false, st⟩ : TM2.Cfg Γ Lab Bool)) hs

-- A fixed vertex fragment prints its exact constraint, with a uniform component bound.
theorem run_vertex_fragment (n i : ℕ) (hi : i < n) (j : Fin 12)
    (xs z : List Bool) (v : Bool) :
    RunLe prog (54 * n + 50)
      ⟨some (.prepare (.vertex j) .left .copy), v,
        update (vertexState n i xs z) .Nr (cnt true (n - (i + 1)))⟩
      ⟨some (afterPattern (.vertex j)), false,
        update (update (vertexState n i xs z) .Nr (cnt true (n - (i + 1)))) .Z
          ((EmitRow.rowChunk (3 * n + 1)
            ((Pattern.vertex j).constraint (vertexBase i))).reverse ++ z)⟩ := by
  let S := update (vertexState n i xs z) .Nr (cnt true (n - (i + 1)))
  let nl := vertexBase i ((Pattern.vertex j).endpoint .left).origin
  let nr := vertexBase i ((Pattern.vertex j).endpoint .right).origin
  have hol : S ((Pattern.vertex j).endpoint .left).origin.key =
      cnt ((Pattern.vertex j).endpoint .left).origin.unit nl := by
    fin_cases j <;> simp [S, nl, vertexBase, Pattern.endpoint, Origin.key, Origin.unit, vertexState]
  have hor : S ((Pattern.vertex j).endpoint .right).origin.key =
      cnt ((Pattern.vertex j).endpoint .right).origin.unit nr := by
    fin_cases j <;> simp [S, nr, vertexBase, Pattern.endpoint, Origin.key, Origin.unit, vertexState]
  have hr := run_pattern (.vertex j) (3 * n + 1) nl nr v S hol hor
    (by simp [S, vertexState]) (by simp [S, vertexState]) (by simp [S, vertexState])
    (by simp [S, vertexState]) (by simp [S, vertexState]) (by simp [S, vertexState])
    (by simp [S, vertexState])
  have hnl : nl ≤ 3 * i := by fin_cases j <;> simp [nl, vertexBase, Pattern.endpoint]
  have hnr : nr ≤ 3 * i := by fin_cases j <;> simp [nr, vertexBase, Pattern.endpoint]
  have hleft := ((Pattern.vertex j).endpoint .left).offset.isLt
  have hright := ((Pattern.vertex j).endpoint .right).offset.isLt
  have hb : 2 * nl + 2 * nr + 4 * (nl + ((Pattern.vertex j).endpoint .left).offset.val) +
      4 * (nr + ((Pattern.vertex j).endpoint .right).offset.val) + 6 * (3 * n + 1) + 20 ≤
      54 * n + 50 := by omega
  have hz : S .Z = z := by simp [S, vertexState]
  rw [hz] at hr
  exact hr.mono hb

-- The accumulator update for a fragment is the same canonical state with a new suffix.
private theorem vertexState_output (n i : ℕ) (xs z out : List Bool) :
    update (update (vertexState n i xs z) .Nr (cnt true (n - (i + 1)))) .Z out =
      update (vertexState n i xs out) .Nr (cnt true (n - (i + 1))) := by
  funext k
  cases k <;> simp [vertexState]

/-- The remaining fixed vertex fragments, starting at a natural index. The clamped index
makes this a total data function; the execution theorem uses only indices below twelve. -/
def vertexTailChunks (n i : ℕ) : ℕ → ℕ → List Bool
  | _, 0 => []
  | j, k + 1 => EmitRow.rowChunk (3 * n + 1)
      ((Pattern.vertex ⟨min j 11, by omega⟩).constraint (vertexBase i)) ++
        vertexTailChunks n i (j + 1) k

-- Every remaining fragment runs on the actual main machine, in its fixed table order.
theorem run_vertex_tail (n i : ℕ) (hi : i < n) (k : ℕ) :
    ∀ (j : Fin 12), j.val + k + 1 = 12 → ∀ (xs z : List Bool) (v : Bool),
      RunLe prog ((k + 1) * (54 * n + 50))
        ⟨some (.prepare (.vertex j) .left .copy), v,
          update (vertexState n i xs z) .Nr (cnt true (n - (i + 1)))⟩
        ⟨some .vertexNext, false,
          update (vertexState n i xs ((vertexTailChunks n i j.val (k + 1)).reverse ++ z))
            .Nr (cnt true (n - (i + 1)))⟩ := by
  induction k with
  | zero =>
    intro j hj xs z v
    have hjval : j.val = 11 := by omega
    have hjfin : j = 11 := Fin.ext hjval
    subst j
    have hr := run_vertex_fragment n i hi 11 xs z v
    rw [vertexState_output] at hr
    simpa [afterPattern, Pattern.next, vertexTailChunks] using hr
  | succ k ih =>
    intro j hj xs z v
    have hnext : j.val + 1 < 12 := by omega
    let j1 : Fin 12 := ⟨j.val + 1, hnext⟩
    let chunk := EmitRow.rowChunk (3 * n + 1) ((Pattern.vertex j).constraint (vertexBase i))
    have r0 := run_vertex_fragment n i hi j xs z v
    rw [vertexState_output] at r0
    have hl : afterPattern (.vertex j) = .prepare (.vertex j1) .left .copy := by
      simp [afterPattern, Pattern.next, hnext, j1]
    rw [hl] at r0
    have r1 := ih j1 (by dsimp [j1]; omega) xs (chunk.reverse ++ z) false
    have total := r0.trans r1
    have hjmin : min j.val 11 = j.val := by omega
    have hfin : (⟨min j.val 11, by omega⟩ : Fin 12) = j := Fin.ext hjmin
    have hb : (54 * n + 50) + (k + 1) * (54 * n + 50) =
        (k + 1 + 1) * (54 * n + 50) := by
      simp only [Nat.add_mul, Nat.one_mul]
      omega
    rw [hb] at total
    simpa [vertexTailChunks, hfin, j1, chunk, List.reverse_append, List.append_assoc] using total

-- The twelve fixed fragments are exactly the pure gadget's ordered row payload.
theorem vertexTailChunks_twelve (n i : ℕ) :
    vertexTailChunks n i 0 12 =
      (vertexConstraints i).flatMap (EmitRow.rowChunk (3 * n + 1)) := by
  simp [vertexTailChunks, vertexConstraints, Pattern.constraint, Pattern.endpoint, Pattern.same,
    vertexBase, site]

-- One vertex consumes its remaining-counter unit and emits all twelve actual fragments.
theorem run_vertex (n i : ℕ) (hi : i < n) (xs z : List Bool) (v : Bool) :
    RunLe prog (12 * (54 * n + 50) + 2)
      ⟨some .vertexLoop, v, vertexState n i xs z⟩
      ⟨some .vertexLoop, false, vertexState n (i + 1) xs
        (((vertexConstraints i).flatMap (EmitRow.rowChunk (3 * n + 1))).reverse ++ z)⟩ := by
  have r0 := run_vertex_enter n i hi xs z v
  have r1 := run_vertex_tail n i hi 11 0 (by decide) xs z true
  change RunLe prog (12 * (54 * n + 50)) _
    ⟨some .vertexNext, false,
      update (vertexState n i xs ((vertexTailChunks n i 0 12).reverse ++ z))
        .Nr (cnt true (n - (i + 1)))⟩ at r1
  rw [vertexTailChunks_twelve] at r1
  have r2 := run_vertex_next n i xs
    (((vertexConstraints i).flatMap (EmitRow.rowChunk (3 * n + 1))).reverse ++ z)
  have rr := ((r0.le le_rfl).trans r1).trans (r2.le le_rfl)
  exact rr.mono (by omega)

/-- Canonical chunks of consecutive vertex gadgets, with every repetition retained. -/
def vertexBatchChunks (n : ℕ) : ℕ → ℕ → List Bool
  | _, 0 => []
  | i, count + 1 => (vertexConstraints i).flatMap (EmitRow.rowChunk (3 * n + 1)) ++
      vertexBatchChunks n (i + 1) count

-- The real vertex loop emits every remaining vertex and then enters edge parsing.
theorem run_vertices (n count : ℕ) :
    ∀ i, i + count = n → ∀ (xs z : List Bool) (v : Bool),
      RunLe prog (count * (12 * (54 * n + 50) + 2) + 1)
        ⟨some .vertexLoop, v, vertexState n i xs z⟩
        ⟨some (.edgeRead true), false,
          vertexState n n xs ((vertexBatchChunks n i count).reverse ++ z)⟩ := by
  induction count with
  | zero =>
    intro i hi xs z v
    have hei : i = n := by omega
    subst i
    simpa [vertexBatchChunks] using (run_vertex_exit n xs z v).le le_rfl
  | succ count ih =>
    intro i hi xs z v
    have hin : i < n := by omega
    let chunk := (vertexConstraints i).flatMap (EmitRow.rowChunk (3 * n + 1))
    have r0 := run_vertex n i hin xs z v
    have r1 := ih (i + 1) (by omega) xs (chunk.reverse ++ z) false
    have total := r0.trans r1
    have hb : (12 * (54 * n + 50) + 2) +
        (count * (12 * (54 * n + 50) + 2) + 1) =
        (count + 1) * (12 * (54 * n + 50) + 2) + 1 := by
      simp only [Nat.add_mul, Nat.one_mul]
      omega
    rw [hb] at total
    simpa [vertexBatchChunks, chunk, List.reverse_append, List.append_assoc] using total

end Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget.EmitMwer
