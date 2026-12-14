/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMemNP.EngineSpec
public import MathlibExt.Computability.TuringMachine.Iteration

/-!
# The final test of the pair-table machine

A one-cell-per-step loop that checks that every cell of the final table is acceptable, and the
resulting polynomial-time test on the final state of the machine.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMemNP

open MetaMathlibExt ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.Fueled

/-- The state of the check: the cells still to test and whether all tested cells were fine. -/
abbrev S2 := List Cell × Bool

/-- One step of the check. -/
def tick2 (s : S2) : S2 := (s.1.tail, s.2 && (s.1.isEmpty || okCell (s.1.headD blank)))

theorem rep_okCell : Rep okCell := by
  have hm := Rep.comp c_mag Rep.isEmpty
  have key := rep_or (rep_or (rep_or c_skip (rep_not c_cov))
    (rep_and (rep_and (rep_not c_neg) (rep_not hm)) c_same))
    (rep_and (rep_and c_neg (rep_not hm)) (rep_not c_same))
  exact key

theorem rep_tick2 : Rep tick2 := by
  have h1 : Rep (fun s : S2 => s.1) := Rep.fst
  have h2 : Rep (fun s : S2 => s.2) := Rep.snd
  have hE := Rep.comp h1 Rep.isEmpty
  have hH := Rep.comp (Rep.comp h1 (Rep.headD blank)) rep_okCell
  have key := Rep.pair (Rep.comp h1 Rep.tail) (rep_and h2 (rep_or hE hH))
  exact key

theorem tick2_growth (s : S2) :
    (bitEncode (tick2 s)).length ≤ (bitEncode s).length + 0 := by
  obtain ⟨cs, ok⟩ := s
  simp only [tick2, len_pair, len_bool]
  have := len_tail cs
  omega

theorem tick2_cons (c : Cell) (cs : List Cell) (ok : Bool) :
    tick2 (c :: cs, ok) = (cs, ok && okCell c) := by
  simp [tick2]

theorem tick2_nil (ok : Bool) : tick2 ([], ok) = ([], ok) := by
  simp [tick2]

theorem tick2_run (cs : List Cell) : ∀ ok : Bool,
    tick2^[cs.length] (cs, ok) = ([], ok && cs.all okCell) := by
  induction cs with
  | nil => intro ok; simp
  | cons c cs ih =>
    intro ok
    rw [List.length_cons, Function.iterate_succ_apply, tick2_cons, ih]
    simp [Bool.and_assoc]

theorem tick2_run_le (cs : List Cell) (ok : Bool) (n : ℕ) (hn : cs.length ≤ n) :
    tick2^[n] (cs, ok) = ([], ok && cs.all okCell) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm, Function.iterate_add_apply, tick2_run]
  have : tick2 ([], ok && cs.all okCell) = ([], ok && cs.all okCell) := tick2_nil _
  exact Function.iterate_fixed this k

theorem length_le_len_cells (cs : List Cell) : cs.length ≤ (bitEncode cs).length := by
  induction cs with
  | nil => simp
  | cons c cs ih => rw [len_cons, List.length_cons]; omega

/-- The final test: the machine finished without a mismatch and every cell is acceptable. -/
def accOf (s : St) : Bool :=
  (tick2^[(bitEncode (s.tabF, s.fin && !s.bad)).length + 1] (s.tabF, s.fin && !s.bad)).2

theorem accOf_eq (s : St) : accOf s = (s.fin && !s.bad && s.tabF.all okCell) := by
  have h := length_le_len_cells s.tabF
  have h2 : (bitEncode s.tabF).length ≤ (bitEncode (s.tabF, s.fin && !s.bad)).length := by
    rw [len_pair]; omega
  unfold accOf
  rw [tick2_run_le s.tabF (s.fin && !s.bad) _ (by omega)]

theorem isPolyTime_accOf : IsPolyTime accOf := by
  have hp : Rep (fun s : St => (s.tabF, s.fin && !s.bad)) :=
    Rep.pair rep_tabF (rep_and rep_fin (rep_not rep_bad))
  have hi := rep_tick2.isPolyTime.iterate 0 tick2_growth
  have hs : IsPolyTime (fun b : S2 => b.2) := Rep.snd.isPolyTime
  exact hp.isPolyTime.comp (hi.comp hs)

end Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMemNP
