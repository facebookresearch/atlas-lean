/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PairedMinCut.EmitWeightedEdge

/-!
# Counting true adjacency bits while preserving their stream

Each input bit contributes one scan step and one restoration step. A true bit increments a
physical unary counter; the temporary reversal is undone before returning to the caller.
-/

@[expose] public section

namespace CSLibExt.Complexity.NPComplete.PairedMinCut.CountTrue

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program
open Cslib.Complexity.Karp
open Cslib.Complexity.SatVerifier (Sym)

/-- Adjacency input, reversal scratch and a unary true-bit count. -/
inductive K | input | scratch | count
  deriving DecidableEq

instance : Fintype K := Fintype.ofList [.input, .scratch, .count]
  (by intro k; cases k <;> decide)

/-- Only the true-bit count carries the unary alphabet. -/
@[reducible] def Γ : K → Type
  | .input | .scratch => Bool
  | .count => Sym

/-- The scan, restoration and terminal states. -/
inductive Lab | scan | restore | done
  deriving DecidableEq

instance : Fintype Lab := Fintype.ofList [.scan, .restore, .done]
  (by intro l; cases l <;> decide)

/-- Scan and count, then move the reversed bits back to their input stack. -/
def prog : Lab → TM2.Stmt Γ Lab Bool
  | .scan => .peek .input (fun _ o => o.isSome) <| .branch id
      (.pop .input (fun _ o => o.getD false) <| .branch id
        (.push .count (fun _ => EmitSS.U) <| .push .scratch (fun _ => true)
          (.goto fun _ => .scan))
        (.push .scratch (fun _ => false) (.goto fun _ => .scan)))
      (.goto fun _ => .restore)
  | .restore => .peek .scratch (fun _ o => o.isSome) <| .branch id
      (.pop .scratch (fun _ o => o.getD false) <| .push .input id (.goto fun _ => .restore))
      (.goto fun _ => .done)
  | .done => .halt

/-- The exact physical stack layout. -/
def st (input scratch : List Bool) (count : ℕ) : ∀ k, List (Γ k)
  | .input => input
  | .scratch => scratch
  | .count => cnt EmitSS.U count

private theorem update_input (x r x' : List Bool) (m : ℕ) :
    update (st x r m) K.input x' = st x' r m := by
  funext k
  cases k <;> simp [st]

private theorem update_scratch (x r r' : List Bool) (m : ℕ) :
    update (st x r m) K.scratch r' = st x r' m := by
  funext k
  cases k <;> simp [st]

private theorem scan_step (b : Bool) (bs r : List Bool) (m : ℕ) (v : Bool) :
    Run prog 1 ⟨some .scan, v, st (b :: bs) r m⟩
      ⟨some .scan, b, st bs (b :: r) (m + b.toNat)⟩ := by
  cases b with
  | false =>
    apply Run.single
    simp [prog, TM2.stepAux, st, update_input, update_scratch]
  | true =>
    apply Run.single
    suffices update (update (st bs r m) K.count (EmitSS.U :: cnt EmitSS.U m))
        K.scratch (true :: r) = st bs (true :: r) (m + 1) by
      simpa [prog, TM2.stepAux, st, update_input, update_scratch] using this
    funext k
    cases k <;> simp [st, cnt_succ]

private theorem scan_run (bs r : List Bool) (m : ℕ) (v : Bool) :
    Run prog (bs.length + 1) ⟨some .scan, v, st bs r m⟩
      ⟨some .restore, false, st [] (bs.reverse ++ r) (m + bs.count true)⟩ := by
  induction bs generalizing r m v with
  | nil => exact Run.single (by simp [prog, TM2.stepAux, st])
  | cons b bs ih =>
    have h := (scan_step b bs r m v).trans (ih (b :: r) (m + b.toNat) b)
    have ht : 1 + (bs.length + 1) = (b :: bs).length + 1 := by simp; omega
    cases b <;> simpa [List.reverse_cons, List.count_cons, List.append_assoc,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h.of_eq ht

private theorem restore_run (bs x : List Bool) (m : ℕ) (v : Bool) :
    Run prog (bs.length + 1) ⟨some .restore, v, st x bs m⟩
      ⟨some .done, false, st (bs.reverse ++ x) [] m⟩ := by
  induction bs generalizing x v with
  | nil => exact Run.single (by simp [prog, TM2.stepAux, st])
  | cons b bs ih =>
    have first : Run prog 1 ⟨some .restore, v, st x (b :: bs) m⟩
        ⟨some .restore, b, st (b :: x) bs m⟩ := by
      apply Run.single
      simp [prog, TM2.stepAux, st, update_input, update_scratch]
    have ht : 1 + (bs.length + 1) = (b :: bs).length + 1 := by simp; omega
    simpa [List.reverse_cons, List.append_assoc] using (first.trans (ih (b :: x) b)).of_eq ht

/-- Add the true-bit count in linear physical time, preserving the input and clearing scratch. -/
theorem run (bs : List Bool) (m : ℕ) (v : Bool) :
    Run prog (2 * bs.length + 2) ⟨some .scan, v, st bs [] m⟩
      ⟨some .done, false, st bs [] (m + bs.count true)⟩ := by
  have first := scan_run bs [] m v
  simp only [List.append_nil] at first
  have last := restore_run bs.reverse [] (m + bs.count true) false
  simp only [List.reverse_reverse, List.append_nil] at last
  exact (first.trans last).of_eq (by simp; omega)

end CSLibExt.Complexity.NPComplete.PairedMinCut.CountTrue
