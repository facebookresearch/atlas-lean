/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.ExplorationBeforeLoop
import Mathlib.Tactic

/-!
# Revisits and unused cycles

Two fair rows permit the Markov continuation $0,0,1$, which a single table cannot produce.
A deterministic table on three states can reach its root with certainty while retaining
a disjoint self-loop; throwing away cyclic tables would give the wrong answer.
-/

noncomputable section

namespace MathlibExtTest.ExplorationBeforeLoop

open MeasureTheory ProbabilityTheory ProbabilityTheory.FirstLoop Finset Function
open MathlibExt.Probability.FiniteMarkovChain MathlibExt.Probability.MarkovChainConstruction
open scoped ENNReal

private def fair : StochasticMatrix 1 where
  prob := fun _ _ ↦ 1 / 2
  nonneg := by intros; norm_num
  row_sum := by intro; norm_num [Fin.sum_univ_two]

private abbrev μ := markovChainMeasure (finiteChainKernel fair) (Measure.dirac 0)
private abbrev mc := isFiniteMarkovChain_markovChainMeasure fair 0
private abbrev st := ae_eval_zero_markovChainMeasure fair 0

example : tableLaw fair {f | ∀ i : Fin 3, f^[i.val] 0 = (![0, 0, 1] : Fin 3 → Fin 2) i} = 0 ∧
    μ {z | ∀ i : Fin 3, z i = (![0, 0, 1] : Fin 3 → Fin 2) i} = ENNReal.ofReal (1 / 4) := by
  let word : Fin 3 → Fin 2 := ![0, 0, 1]
  have H := inconsistent_continuation mc st word rfl (0 : Fin 2) 1 (by decide) (by decide)
  refine ⟨H.1, H.2.trans ?_⟩
  norm_num [word, fair, Fin.prod_univ_two, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]

example : μ {z | trace {1} z = ⟨1, (![0, 0] : Fin 2 → Fin 2)⟩} = ENNReal.ofReal (1 / 2) ∧
    μ {z | trace {1} z = ⟨1, (![0, 1] : Fin 2 → Fin 2)⟩} = ENNReal.ofReal (1 / 2) := by
  constructor
  · rw [trace_atom mc st]
    norm_num [fair, Fin.prod_univ_one, Fin.forall_fin_one, Fin.exists_fin_one,
      Function.injective_of_subsingleton]
  · rw [trace_atom mc st]
    norm_num [fair, Fin.prod_univ_one, Fin.forall_fin_one, Fin.exists_fin_one,
      Function.injective_of_subsingleton]

private def arrows : Fin 3 → Fin 3 := ![2, 1, 2]
private def deterministic : StochasticMatrix 2 where
  prob a b := if arrows a = b then 1 else 0
  nonneg := by intros; split <;> norm_num
  row_sum := by intro a; simp

example : let ν := markovChainMeasure (finiteChainKernel deterministic) (Measure.dirac 0)
    ν {z | z (stop {2} z) = 2} = 1 ∧ (∀ n : ℕ, arrows^[n] 1 ≠ 2) := by
  refine ⟨?_, fun n ↦ ?_⟩
  · rw [root_before_loop deterministic 0 {2} (mem_singleton_self _), sum_eq_single arrows]
    · rw [ite_eq_left (show ∃ k : Fin (({2} : Finset (Fin 3))ᶜ.card + 1),
        (fun a ↦ if a ∈ ({2} : Finset (Fin 3)) then a else arrows a)^[k.val] 0 = 2 from
          ⟨⟨1, by decide⟩, by decide⟩)]
      simp [deterministic]
    · intro f _ ne
      obtain ⟨a, ha⟩ := Function.ne_iff.mp ne
      split
      · apply Finset.prod_eq_zero (mem_univ a); simp [deterministic, ha.symm]
      · rfl
    · simp
  · rw [iterate_fixed (show arrows 1 = 1 by decide)]; decide

-- Reaching state one queries row zero only, not the outgoing edge from the new root.
example : let E := {f : Fin 2 → Fin 2 | trace {1} (fun i ↦ f^[i] 0) = ⟨1, ![0, 1]⟩}
    let T : Finset (Fin 2) := {1}
    ((tableLaw fair)[|E]).map (fun f (a : T) ↦ f a) {fun _ ↦ 0} = ENNReal.ofReal (1 / 2) := by
  let word : Fin 2 → Fin 2 := ![0, 1]
  let E := {f : Fin 2 → Fin 2 | trace {1} (fun i ↦ f^[i] 0) = ⟨1, word⟩}
  let T : Finset (Fin 2) := {1}
  have row (a b : Fin 2) : finiteChainKernel fair a {b} = ENNReal.ofReal (1 / 2) := by
    simpa [fair] using finiteChainKernel_apply fair a {b}
  have mass : tableLaw fair E ≠ 0 := by
    apply ne_of_gt ((table_trace_pos_iff fair 0 {1} word).mpr ?_)
    norm_num [word, fair, Fin.forall_fin_one, Function.injective_of_subsingleton]
  have D := unqueried_given_trace fair 0 {1} word T (by decide) mass
  change ((tableLaw fair)[|E]).map (fun f (a : T) ↦ f a) {fun _ ↦ 0} = _
  rw [show ((tableLaw fair)[|E]).map (fun f (a : T) ↦ f a) = _ from D, Measure.pi_singleton]
  simp [row, T]

-- The word 0,1 is a valid root hit at the first step but the transition 0→1 has mass zero.
example : tableLaw deterministic {f | trace {1} (fun i ↦ f^[i] 0) =
    ⟨1, (![0, 1] : Fin 2 → Fin 3)⟩} = 0 := by
  apply nonpos_iff_eq_zero.mp
  rw [← not_lt, table_trace_pos_iff]
  intro h
  have e := h.2 (0 : Fin 1)
  norm_num [deterministic, arrows] at e

end MathlibExtTest.ExplorationBeforeLoop
