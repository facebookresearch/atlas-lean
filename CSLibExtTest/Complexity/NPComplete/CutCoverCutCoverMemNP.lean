/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CutCoverCutCoverMemNP
import Mathlib.Tactic.FinCases

/-!
# CUT COVER NP membership tests

The tests exercise sparse positive instances, a triangle requiring two cuts, zero-cut bounds,
malformed instances, decoding failure, and a noncanonical natural-number payload. They also
extract the verifier promised by NP membership and test its bounded-certificate behavior.
-/

namespace CSLibExtTest.Complexity.NPComplete.CutCoverCutCoverMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CutCover
open MetaMathlibExt.Complexity.NPComplete.GraphColoring

private theorem path_feasible (n : ℕ) (hn : 3 ≤ n) :
    CutCoverFeasible (n, [(0, 1), (1, 2)], 1) := by
  refine ⟨1, le_rfl, (fun _ => {⟨1, by omega⟩}), fun u v huv => ⟨0, ?_⟩⟩
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at huv
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at huv
  simp only [Finset.mem_singleton, Fin.ext_iff]
  omega

private theorem path_yes (n : ℕ) (hn : 3 ≤ n) :
    cutCoverDec (bitEncode ((n, [(0, 1), (1, 2)], 1) : GraphColoringInstance)) = true := by
  classical
  simp only [cutCoverDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨?_, path_feasible n hn⟩
  simp [WellFormed]
  omega

private theorem triangle_one_no :
    ¬ CutCoverFeasible (3, [(0, 1), (1, 2), (0, 2)], 1) := by
  rintro ⟨m, hm, V, hV⟩
  change m ≤ 1 at hm
  obtain ⟨j, h01⟩ := hV 0 1 (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  have hm' : m = 1 := by have := j.isLt; omega
  subst m
  obtain ⟨k, h12⟩ := hV 1 2 (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  obtain ⟨l, h02⟩ := hV 0 2 (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  fin_cases j
  fin_cases k
  fin_cases l
  tauto

private theorem triangle_two_yes :
    cutCoverDec (bitEncode ((3, [(0, 1), (1, 2), (0, 2)], 2) : GraphColoringInstance)) = true := by
  classical
  simp only [cutCoverDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed], 2, le_rfl, (fun j => if j = 0 then {0} else {1}), ?_⟩
  intro u v huv
  fin_cases u <;> fin_cases v <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph] at huv
  all_goals first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩

private theorem triangle_rejected :
    cutCoverDec (bitEncode ((3, [(0, 1), (1, 2), (0, 2)], 1) : GraphColoringInstance)) = false := by
  classical
  simp [cutCoverDec, triangle_one_no]

private theorem no_cut_rejected :
    cutCoverDec (bitEncode ((3, [(0, 1)], 0) : GraphColoringInstance)) = false := by
  classical
  have hn : ¬ CutCoverFeasible (3, [(0, 1)], 0) := by
    rintro ⟨m, hm, V, hV⟩
    change m ≤ 0 at hm
    have hm' : m = 0 := by omega
    subst m
    obtain ⟨j, -⟩ := hV 0 1 (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
    exact Fin.elim0 j
  simp [cutCoverDec, hn]

private theorem empty_cover_yes :
    cutCoverDec (bitEncode ((3, [], 0) : GraphColoringInstance)) = true := by
  classical
  simp only [cutCoverDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed], 0, le_rfl, Fin.elim0, ?_⟩
  simp [Graph, Cslib.Complexity.Karp.edgeGraph]

private theorem malformed_rejected (i : GraphColoringInstance) (h : ¬ WellFormed i) :
    cutCoverDec (bitEncode i) = false := by
  classical
  simp [cutCoverDec, h]

example : cutCoverDec (bitEncode ((3, [(0, 3)], 1) : GraphColoringInstance)) = false :=
  malformed_rejected _ (by simp [WellFormed])

example : cutCoverDec (bitEncode ((3, [(1, 1)], 1) : GraphColoringInstance)) = false :=
  malformed_rejected _ (by simp [WellFormed])

example : cutCoverDec (bitEncode ((3, [(0, 1), (0, 1)], 1) : GraphColoringInstance)) = false :=
  malformed_rejected _ (by simp [WellFormed])

example : cutCoverDec (bitEncode ((3, [(0, 1), (1, 0)], 1) : GraphColoringInstance)) = false :=
  malformed_rejected _ (by simp [WellFormed])

example : cutCoverDec [] = false := by
  have hd : bitDecode (α := GraphColoringInstance) [] = none := rfl
  simp [cutCoverDec, hd]

example : cutCoverDec (bitEncode ((2 ^ 100, [(0, 1), (1, 2)], 1) : GraphColoringInstance)) = true :=
  path_yes _ (by decide)

example : cutCoverDec (delimit [false, false] ++
    bitEncode (([(0, 1), (1, 2)], 1) : List (ℕ × ℕ) × ℕ)) = true := by
  classical
  have hd : bitDecode (α := GraphColoringInstance) (delimit [false, false] ++
      bitEncode (([(0, 1), (1, 2)], 1) : List (ℕ × ℕ) × ℕ)) =
      some (4, [(0, 1), (1, 2)], 1) := rfl
  simp only [cutCoverDec, hd, decide_eq_true_eq]
  exact ⟨by simp [WellFormed], path_feasible 4 (by decide)⟩

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval
      (bitEncode ((3, [(0, 1), (1, 2)], 1) : GraphColoringInstance)).length ∧
      R (bitEncode ((3, [(0, 1), (1, 2)], 1) : GraphColoringInstance), w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval
      (bitEncode ((3, [(0, 1), (1, 2), (0, 2)], 1) : GraphColoringInstance)).length →
      R (bitEncode ((3, [(0, 1), (1, 2), (0, 2)], 1) : GraphColoringInstance), w) = false) := by
  obtain ⟨p, R, hR, h⟩ := cutCover_mem_NP
  refine ⟨p, R, hR, (h _).mp (path_yes 3 (by decide)), fun w hw => ?_⟩
  cases hr : R (bitEncode ((3, [(0, 1), (1, 2), (0, 2)], 1) : GraphColoringInstance), w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [triangle_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.CutCoverCutCoverMemNP
