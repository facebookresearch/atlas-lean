/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphEmitterFinishRuns

/-! # Composed final output execution

Budget, row payload, and width are emitted only after the graph input has been consumed.
The execution proof composes actual host runs with explicit physical scratch hypotheses.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget.EmitMwer

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open Cslib.Complexity.Karp MetaMathlibExt.BitstringEncoding

private theorem converter_not_width (k : EmitSS.K) : unaryEmbedding.e k ≠ K.W := by
  cases k <;> decide

private theorem converter_not_rows (k : EmitSS.K) : unaryEmbedding.e k ≠ K.Z := by
  cases k <;> decide

-- All physical finish phases compose to the canonical width/rows/budget output order.
theorem run_finish (budget width : ℕ) (bits out : List Bool) (v : Bool)
    (S : ∀ k, List (Γ k)) (hK : S .Kb = cnt true budget) (hW : S .W = cnt true width)
    (hZ : S .Z = bits.reverse) (hO : S .O = out) (hX : S .X = [])
    (hA : S (.un .A) = []) (hH : S (.un .H) = []) (hT : S (.un .T) = []) :
    ∃ U, RunLe prog (711 * budget + 709 * width + bits.length + 614)
      ⟨some .finishBudget, v, S⟩ ⟨some .done, false, U⟩ ∧
      U .O = delimit (Computability.encodeNat width) ++ bits ++
        false :: (Computability.encodeNat budget ++ out) := by
  let S0 := update (update S .Kb []) (.un .A) (cnt EmitSS.U budget)
  have r0 := run_finish_budget budget v S hK hA
  obtain ⟨w1, S1, r1, ho1, ha1, hh1, ht1, hx1, hf1⟩ :=
    run_budget_converter budget out false S0
      (by simp [S0]) (by simp [S0, hH]) (by simp [S0, hT])
      (by simp [S0, hO]) (by simp [S0, hX])
  have hw1 : S1 .W = cnt true width := by
    rw [hf1 .W converter_not_width]
    simp [S0, hW]
  have hz1 : S1 .Z = bits.reverse := by
    rw [hf1 .Z converter_not_rows]
    simp [S0, hZ]
  let S2 := update S1 .O (false :: S1 .O)
  have r2 := run_finish_separator w1 S1
  obtain ⟨w3, S3, r3, hz3, ho3, hf3⟩ := run_finish_rows bits
    (false :: (Computability.encodeNat budget ++ out)) w1 S2
    (by simp [S2, hz1]) (by simp [S2, ho1])
  have hw3 : S3 .W = cnt true width := by
    rw [hf3 .W (by decide) (by decide)]
    simp [S2, hw1]
  have ha3 : S3 (.un .A) = [] := by
    rw [hf3 (.un .A) (by decide) (by decide)]
    simp [S2, ha1]
  have hh3 : S3 (.un .H) = [] := by
    rw [hf3 (.un .H) (by decide) (by decide)]
    simp [S2, hh1]
  have ht3 : S3 (.un .T) = [] := by
    rw [hf3 (.un .T) (by decide) (by decide)]
    simp [S2, ht1]
  let S4 := update (update S3 .W []) (.un .A) (cnt EmitSS.U width)
  have r4 := run_finish_width width w3 S3 hw3 ha3
  obtain ⟨U, r5, ho5, _, _, _, _⟩ := run_width_converter width
    (bits ++ false :: (Computability.encodeNat budget ++ out)) false S4
    (by simp [S4]) (by simp [S4, hh3]) (by simp [S4, ht3]) (by simp [S4, ho3])
  have rr := (((((r0.le le_rfl).trans r1).trans (r2.le le_rfl)).trans
    (r3.le le_rfl)).trans (r4.le le_rfl)).trans r5
  refine ⟨U, rr.mono (by omega), ?_⟩
  simpa only [List.append_assoc] using ho5

end Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget.EmitMwer
