/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphEmitterExecution

/-! # Accepted-edge stream execution

Endpoint parsing, validation, loop detection, edge-row emission, and counter cleanup compose
on the physical main-machine states. Invalid words and final global bounds are separate work.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget.EmitMwer

open Turing Function MetaMathlibExt.TM2Program

-- A nonloop edge adds three physical budget units before its first fragment.
theorem run_addBudget (n budget u v : ℕ) (xs z : List Bool) :
    Run prog 1 ⟨some .addBudget, false, edgeState n budget u v xs z⟩
      ⟨some (.prepare (.edge 0) .left .copy), false, edgeState n (budget + 3) u v xs z⟩ := by
  apply Run.single
  have hs : update (edgeState n budget u v xs z) .Kb
      (true :: true :: true :: edgeState n budget u v xs z .Kb) =
        edgeState n (budget + 3) u v xs z := by
    funext k
    cases k <;> simp [edgeState, cnt, List.replicate_succ, Nat.add_comm]
  simpa only [prog, go, TM2.stepAux, update_self, update_idem] using
    congrArg
      (fun st => (⟨some (.prepare (.edge 0) .left .copy), false, st⟩ : TM2.Cfg Γ Lab Bool)) hs

private theorem afterComparison_nonloop (u v : ℕ) (h : u ≠ v) :
    afterComparison .loop (compare u v) = .addBudget := by
  cases hc : compare u v with
  | lt => rfl
  | gt => rfl
  | eq => exact False.elim (h (Nat.compare_eq_eq.1 hc))

-- A valid nonloop edge consumes its complete encoding and emits all nine fragments.
theorem run_nonloop_edge (n budget u v : ℕ) (hu : u < n) (hv : v < n) (hne : u ≠ v)
    (xs z : List Bool) (flag : Bool) :
    RunLe prog (505 * n + 469)
      ⟨some (.edgeRead true), flag,
        edgeState n budget 0 0 (cnt true u ++ false :: (cnt true v ++ false :: xs)) z⟩
      ⟨some (.edgeRead true), false, edgeState n (budget + 3) 0 0 xs
        (((edgeConstraints (u, v)).flatMap (EmitRow.rowChunk (3 * n + 1))).reverse ++ z)⟩ := by
  have r0 := run_read_edge n budget u v xs z flag
  have r1 := run_bound_checks n budget u v hu hv xs z false
  rw [afterComparison_nonloop u v hne] at r1
  have r2 := run_addBudget n budget u v xs z
  have r3 := run_edge_rows n (budget + 3) u v hu hv xs z false
  have rr := (((r0.le le_rfl).trans r1).trans (r2.le le_rfl)).trans r3
  exact rr.mono (by omega)

-- A valid loop is ignored only after both endpoint checks, leaving rows and budget unchanged.
theorem run_loop_edge (n budget u : ℕ) (hu : u < n) (xs z : List Bool) (flag : Bool) :
    RunLe prog (19 * n + 18)
      ⟨some (.edgeRead true), flag,
        edgeState n budget 0 0 (cnt true u ++ false :: (cnt true u ++ false :: xs)) z⟩
      ⟨some (.edgeRead true), false, edgeState n budget 0 0 xs z⟩ := by
  have r0 := run_read_edge n budget u u xs z flag
  have r1 := run_bound_checks n budget u u hu hu xs z false
  rw [Nat.compare_eq_eq.2 rfl] at r1
  have r2 := run_clearEdge n budget u u xs z false
  have rr := ((r0.le le_rfl).trans r1).trans r2
  exact rr.mono (by omega)

/-- A physical unary pair word, including both endpoint delimiters. -/
def edgeWord (e : ℕ × ℕ) : List Bool := cnt true e.1 ++ false :: (cnt true e.2 ++ [false])

/-- A stream retains edge order and multiplicity, including valid loops. -/
def edgeWords (es : List (ℕ × ℕ)) : List Bool := es.flatMap edgeWord

/-- Only nonloop edges contribute row payload to the reverse accumulator. -/
def edgeBatchChunks (n : ℕ) (es : List (ℕ × ℕ)) : List Bool :=
  (nonloops es).flatMap fun e => (edgeConstraints e).flatMap (EmitRow.rowChunk (3 * n + 1))

-- Every valid encoded edge executes, preserving order and multiplicity in the row batch.
theorem run_edge_stream (n : ℕ) (es : List (ℕ × ℕ))
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (budget : ℕ) (z : List Bool) (flag : Bool) :
    ∃ w, RunLe prog (es.length * (505 * n + 469))
      ⟨some (.edgeRead true), flag, edgeState n budget 0 0 (edgeWords es) z⟩
      ⟨some (.edgeRead true), w, edgeState n (budget + 3 * (nonloops es).length) 0 0 []
        ((edgeBatchChunks n es).reverse ++ z)⟩ := by
  induction es generalizing budget z flag with
  | nil =>
    refine ⟨flag, ?_⟩
    simpa [edgeWords, edgeBatchChunks, nonloops] using
      (Run.zero (M := prog) ⟨some (.edgeRead true), flag, edgeState n budget 0 0 [] z⟩).le le_rfl
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    have hu := (hes (u, v) (by simp)).1
    have hv := (hes (u, v) (by simp)).2
    have hes' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => hes e (by simp [he])
    by_cases hne : u = v
    · subst v
      have r0 := run_loop_edge n budget u hu (edgeWords es) z flag
      obtain ⟨w, r1⟩ := ih hes' budget z false
      have rr := r0.trans r1
      refine ⟨w, ?_⟩
      have hb : (19 * n + 18) + es.length * (505 * n + 469) ≤
          (es.length + 1) * (505 * n + 469) := by
        simp only [Nat.add_mul, Nat.one_mul]
        omega
      simpa [edgeWords, edgeWord, edgeBatchChunks, nonloops, List.append_assoc] using rr.mono hb
    · have r0 := run_nonloop_edge n budget u v hu hv hne (edgeWords es) z flag
      let chunk := (edgeConstraints (u, v)).flatMap (EmitRow.rowChunk (3 * n + 1))
      obtain ⟨w, r1⟩ := ih hes' (budget + 3) (chunk.reverse ++ z) false
      have rr := r0.trans r1
      refine ⟨w, ?_⟩
      have hb : (505 * n + 469) + es.length * (505 * n + 469) =
          (es.length + 1) * (505 * n + 469) := by
        simp only [Nat.add_mul, Nat.one_mul]
        omega
      rw [hb] at rr
      simpa [edgeWords, edgeWord, edgeBatchChunks, nonloops, hne, chunk, List.append_assoc,
        List.reverse_append, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using rr

end Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget.EmitMwer
