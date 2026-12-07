/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.RNA.Probing
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! Source-grounded tests for probing weights, loop energies, and normalized RNA ensembles. -/

open Cslib.Bioinformatics.RNA
open Probing

namespace Cslib.Bioinformatics.RNA.ProbingTest

-- Both endpoints are paired; an exterior nucleotide is still unpaired.
example : (unpairedIndicator {(0, 4)} 0, unpairedIndicator {(0, 4)} 4,
    unpairedIndicator {(0, 4)} 5) = (0, 0, 1) := by
  norm_num [unpairedIndicator]

-- Raw distances catch omitted unpaired positions, even when a missing factor would cancel
-- from all normalized probabilities. The last nucleotide is exterior to the pair.
example :
    probingDistance ![0, 1, 0, 1 / 2, 1 / 4, 0] ∅ = 17 / 4 ∧
    probingDistance ![0, 1, 0, 1 / 2, 1 / 4, 0] {(0, 4)} = 11 / 4 := by
  norm_num [probingDistance, unpairedIndicator, Fin.sum_univ_succ]

-- A non-unit thermal energy distinguishes the paper's parameter from a dimensionless one.
private theorem two_weights : probingWeight ![0, 1 / 4] 2 4 ∅ = Real.exp (-(7 / 8 : ℝ)) ∧
    probingWeight ![0, 1 / 4] 2 4 {(0, 1)} = Real.exp (-(1 / 8 : ℝ)) := by
  simp only [probingWeight_eq_exp]
  norm_num [probingDistance, unpairedIndicator, Fin.sum_univ_succ]

private theorem structures_short {B : Type*} (pair : B → B → Prop) (m : ℕ) (s : List B)
    (h : s.length ≤ m + 1) : PartitionFunction.structures pair m s = {∅} := by
  ext P
  rw [PartitionFunction.mem_structures, Finset.mem_singleton]
  constructor
  · intro hs
    apply Finset.eq_empty_of_forall_notMem
    intro p hp
    have hl := hs.loop p hp
    obtain ⟨a, b, _, hb, _⟩ := hs.compl p hp
    have hbnd : p.2 < s.length := (List.getElem?_eq_some_iff.mp hb).choose
    omega
  · rintro rfl
    constructor <;> simp

-- The empty sequence has no nucleotide penalties and exactly one structure.
example (E : Zuker.LoopEnergy) (β RT : ℝ) :
    Probing.partitionFunction (fun _ _ : Unit => True) 3 [] E Fin.elim0 β RT = 1 := by
  rw [Probing.partitionFunction, structures_short _ _ _ (by decide)]
  simp [Zuker.freeEnergy, probingWeight]

private theorem singleton_partition (E : Zuker.LoopEnergy) :
    Probing.partitionFunction (fun _ _ : Unit => True) 3 [()] E (fun _ => 0) 2 4 =
      Real.exp (-(1 / 2 : ℝ)) := by
  rw [Probing.partitionFunction, structures_short _ _ _ (by decide)]
  norm_num [Zuker.freeEnergy, probingWeight, unpairedIndicator, Fin.prod_univ_succ]

-- An unpaired penalty can put the partition strictly below one, without harming normalization.
example (E : Zuker.LoopEnergy) :
    Probing.partitionFunction (fun _ _ : Unit => True) 3 [()] E (fun _ => 0) 2 4 < 1 := by
  rw [singleton_partition]
  exact Real.exp_lt_one_iff.mpr (by norm_num)

example (E : Zuker.LoopEnergy) :
    structureProb (fun _ _ : Unit => True) 3 [()] E (fun _ => 0) 2 4 ∅ = 1 := by
  have h : ∅ ∈ PartitionFunction.structures (fun _ _ : Unit => True) 3 [()] := by
    rw [structures_short _ _ _ (by decide)]
    simp
  rw [structureProb, ite_eq_left h, singleton_partition]
  norm_num [Zuker.freeEnergy, probingWeight, unpairedIndicator, Fin.prod_univ_succ]

private theorem two_structures :
    PartitionFunction.structures (fun a b : Bool => a ≠ b) 0 [false, true] =
      {∅, {(0, 1)}} := by
  ext P
  rw [PartitionFunction.mem_structures]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hs
    have hsub : P ⊆ {(0, 1)} := by
      intro p hp
      have hl := hs.loop p hp
      obtain ⟨a, b, _, hb, _⟩ := hs.compl p hp
      have hbnd : p.2 < 2 := by simpa using (List.getElem?_eq_some_iff.mp hb).choose
      exact Finset.mem_singleton.mpr (Prod.ext (by omega) (by omega))
    exact Finset.subset_singleton_iff.mp hsub
  · rintro (rfl | rfl) <;> constructor <;> simp

private def hairpinFour : Zuker.LoopEnergy :=
  ⟨fun _ _ => 4, fun _ _ _ _ => 0, 0, 0, 0⟩

-- A hairpin energy of four contributes exp(-1), in addition to the probing factor exp(-1/8).
private theorem two_partition :
    Probing.partitionFunction (fun a b : Bool => a ≠ b) 0 [false, true]
      hairpinFour ![0, 1 / 4] 2 4 =
        Real.exp (-(7 / 8 : ℝ)) + Real.exp (-(9 / 8 : ℝ)) := by
  rw [Probing.partitionFunction, two_structures]
  norm_num [Zuker.freeEnergy, Zuker.loopEnergy, Zuker.branches, Zuker.Encloses,
    hairpinFour, two_weights.1, two_weights.2, ← Real.exp_add]

-- The pair is normalized by the full partition, not by its own restricted numerator.
example : pairProb (fun a b : Bool => a ≠ b) 0 [false, true]
    hairpinFour ![0, 1 / 4] 2 4 0 1 =
      Real.exp (-(9 / 8 : ℝ)) /
        (Real.exp (-(7 / 8 : ℝ)) + Real.exp (-(9 / 8 : ℝ))) := by
  rw [pairProb_eq_quotient, two_partition, two_structures, Finset.sum_filter]
  norm_num [Zuker.freeEnergy, Zuker.loopEnergy, Zuker.branches, Zuker.Encloses,
    hairpinFour, two_weights.2, ← Real.exp_add]

-- The same complementary pair becomes impossible when the minimum hairpin size is three.
example (E : Zuker.LoopEnergy) (β RT : ℝ) :
    pairProb (fun a b : Bool => a ≠ b) 3 [false, true] E ![0, 1 / 4] β RT 0 1 = 0 := by
  apply pairProb_eq_zero_of_not_candidate
  norm_num

example (E : Zuker.LoopEnergy) (β RT : ℝ) :
    pairProb (fun a b : Bool => a ≠ b) 0 [false, true] E ![0, 1 / 4] β RT 0 2 = 0 := by
  apply pairProb_eq_zero_of_not_candidate
  norm_num [PartitionFunction.CanPair]

private theorem four_structures :
    PartitionFunction.structures (fun a b : ℕ => a + b = 3) 0 [0, 1, 2, 3] =
      ({(0, 3), (1, 2)} : Finset (ℕ × ℕ)).powerset := by
  ext P
  rw [PartitionFunction.mem_structures, Finset.mem_powerset]
  constructor
  · intro hs
    rintro ⟨i, j⟩ hp
    have hl := hs.loop (i, j) hp
    obtain ⟨a, b, ha, hb, hc⟩ := hs.compl (i, j) hp
    have hi : i < 4 := by simpa using (List.getElem?_eq_some_iff.mp ha).choose
    have hj : j < 4 := by simpa using (List.getElem?_eq_some_iff.mp hb).choose
    interval_cases i <;> interval_cases j <;> norm_num at ha hb hl ⊢ <;> omega
  · intro hP
    have hs : Nussinov.IsStructure (fun a b : ℕ => a + b = 3) 0 [0, 1, 2, 3]
        {(0, 3), (1, 2)} := by
      constructor <;> simp
    exact ⟨fun p hp => hs.loop p (hP hp), fun p hp => hs.compl p (hP hp),
      fun p hp q hq => hs.disjoint p (hP hp) q (hP hq),
      fun p hp q hq => hs.noncrossing p (hP hp) q (hP hq)⟩

private def stackFour : Zuker.LoopEnergy :=
  ⟨fun _ _ => 0, fun _ _ _ _ => 4, 0, 0, 0⟩

-- Both singleton hairpins cost zero, but nesting them changes the outer loop into a stack.
-- No fixed additive pair weights can agree with all three of these energies.
private theorem four_energies :
    Zuker.freeEnergy stackFour {(0, 3)} = 0 ∧
    Zuker.freeEnergy stackFour {(1, 2)} = 0 ∧
    Zuker.freeEnergy stackFour {(0, 3), (1, 2)} = 4 := by
  norm_num [Zuker.freeEnergy, Zuker.loopEnergy, Zuker.branches, Zuker.Encloses,
    Finset.filter_insert, Finset.filter_singleton, stackFour]

-- At β = 0 the loop energy is retained: the partition is 3 + exp(-2), not 4.
example : Probing.partitionFunction (fun a b : ℕ => a + b = 3) 0 [0, 1, 2, 3]
    stackFour (fun _ => 0) 0 2 = 3 + Real.exp (-2) := by
  rw [partitionFunction_zero, four_structures]
  have hps : ({(0, 3), (1, 2)} : Finset (ℕ × ℕ)).powerset =
      {∅, {(0, 3)}, {(1, 2)}, {(0, 3), (1, 2)}} := by decide
  have he : Zuker.freeEnergy stackFour ∅ = 0 := by simp [Zuker.freeEnergy]
  rw [hps, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [four_energies.1, four_energies.2.1, four_energies.2.2, he, ← add_assoc]

-- The common missing-data factor cancels from probabilities; the loop-energy bias remains.
example (β : ℝ) : pairProb (fun a b : Bool => a ≠ b) 0 [false, true]
    hairpinFour (fun _ => 1 / 2) β 4 0 1 = Real.exp (-1) / (1 + Real.exp (-1)) := by
  unfold pairProb
  simp_rw [structureProb_half]
  rw [two_structures, Finset.sum_filter]
  norm_num [structureProb, Probing.partitionFunction, two_structures,
    Zuker.freeEnergy, Zuker.loopEnergy, Zuker.branches, Zuker.Encloses, hairpinFour]

-- An inadmissible structure receives zero probability rather than an unnormalized mass.
example (E : Zuker.LoopEnergy) (β RT : ℝ) :
    structureProb (fun a b : Bool => a ≠ b) 0 [false, true] E ![0, 1 / 4] β RT {(0, 2)} = 0 := by
  simp [structureProb, two_structures]

end Cslib.Bioinformatics.RNA.ProbingTest
