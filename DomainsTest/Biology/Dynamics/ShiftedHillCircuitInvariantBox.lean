/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ShiftedHillCircuitInvariantBox
import Mathlib.Tactic.NormNum

/-!
# Tests of the shifted Hill circuit

A two-gene circuit has an activating link of fold change two and an inhibitory link of fold
change one half at each gene, with basal and degradation rates two and Hill coefficients two.
Its invariant coordinate intervals are `[1 / 2, 2]`.

The private definitions `DomainsTest.Biology.ShiftedHillCircuit.regulators` and
`DomainsTest.Biology.ShiftedHillCircuit.fold` specify the links.
`DomainsTest.Biology.ShiftedHillCircuit.box_description` identifies the invariant box.

The examples specialize
`WantedExt.Biology.ShiftedHillCircuitWanted.shiftedHill_invariant_box` to check link values,
limits, both monotonicity cases, production bounds and sharpness, forward invariance,
attraction from both sides of the box, and equilibrium containment and existence.

Source: B. Huang, M. Lu, D. Jia, E. Ben-Jacob, H. Levine, J. N. Onuchic,
"Interrogating the topological robustness of gene regulatory circuits by
randomization", PLoS Computational Biology 13(3) (2017) e1005456, Methods
(Equations (1)-(2), parameter randomization, the half-functional rule) and Results,
"RACIPE as an unbiased method to predict robust gene states for a gene circuit",
https://doi.org/10.1371/journal.pcbi.1005456 (PMC5391964).
-/

@[expose] public section

namespace DomainsTest.Biology.ShiftedHillCircuit

open Domains.Biology.Dynamics.ShiftedHillCircuit
open WantedExt.Biology.ShiftedHillCircuitWanted
open Filter Topology

private def regulators (_ : Fin 2) : Finset (Fin 2) := Finset.univ

private noncomputable def fold (j _ : Fin 2) : ℝ := if j = 0 then 2 else 1 / 2

private theorem box_description (X : Fin 2 → ℝ) :
    X ∈ invariantBox regulators (fun _ => 2) (fun _ => 2) fold ↔
      ∀ i, X i ∈ Set.Icc (1 / 2 : ℝ) 2 := by
  norm_num [invariantBox, minProduction, maxProduction, regulators, fold, Fin.prod_univ_two]

example : shiftedHill 2 1 2 0 = 1 ∧ shiftedHill (1 / 2) 1 2 0 = 1 := by
  have properties :=
    shiftedHill_invariant_box regulators (fun _ => 2) (fun _ => 2) fold
      (fun _ _ => 1) (fun _ _ => 2)
      (by intro i; norm_num) (by intro i; norm_num)
      (by intro i j hj; norm_num) (by intro i j hj; norm_num)
      (by intro i j hj; dsimp [fold]; split <;> norm_num)
  exact ⟨properties.1 0 0 (Finset.mem_univ _), properties.1 0 1 (Finset.mem_univ _)⟩

example : Tendsto (shiftedHill 2 1 2) atTop (𝓝 2) ∧
    Tendsto (shiftedHill (1 / 2) 1 2) atTop (𝓝 (1 / 2)) := by
  have properties :=
    shiftedHill_invariant_box regulators (fun _ => 2) (fun _ => 2) fold
      (fun _ _ => 1) (fun _ _ => 2)
      (by intro i; norm_num) (by intro i; norm_num)
      (by intro i j hj; norm_num) (by intro i j hj; norm_num)
      (by intro i j hj; dsimp [fold]; split <;> norm_num)
  exact ⟨properties.2.1 0 0 (Finset.mem_univ _), properties.2.1 0 1 (Finset.mem_univ _)⟩

example : shiftedHill 2 1 2 1 ≤ shiftedHill 2 1 2 3 ∧
    shiftedHill (1 / 2) 1 2 3 ≤ shiftedHill (1 / 2) 1 2 1 := by
  have properties :=
    shiftedHill_invariant_box regulators (fun _ => 2) (fun _ => 2) fold
      (fun _ _ => 1) (fun _ _ => 2)
      (by intro i; norm_num) (by intro i; norm_num)
      (by intro i j hj; norm_num) (by intro i j hj; norm_num)
      (by intro i j hj; dsimp [fold]; split <;> norm_num)
  have hm := properties.2.2.1 0 0 (Finset.mem_univ _) (by norm_num [fold])
  have ha := properties.2.2.2.1 0 1 (Finset.mem_univ _) (by norm_num [fold])
  exact ⟨hm (by norm_num) (by norm_num) (by norm_num),
    ha (by norm_num) (by norm_num) (by norm_num)⟩

example (X : Fin 2 → ℝ) (hX : ∀ j, 0 ≤ X j) :
    1 ≤ 2 * (shiftedHill 2 1 2 (X 0) * shiftedHill (1 / 2) 1 2 (X 1)) ∧
    2 * (shiftedHill 2 1 2 (X 0) * shiftedHill (1 / 2) 1 2 (X 1)) ≤ 4 := by
  have properties :=
    shiftedHill_invariant_box regulators (fun _ => 2) (fun _ => 2) fold
      (fun _ _ => 1) (fun _ _ => 2)
      (by intro i; norm_num) (by intro i; norm_num)
      (by intro i j hj; norm_num) (by intro i j hj; norm_num)
      (by intro i j hj; dsimp [fold]; split <;> norm_num)
  have h := properties.2.2.2.2.1 0 X hX
  norm_num [regulators, fold, minProduction, maxProduction, Fin.prod_univ_two] at h
  exact h

example : IsLUB {p : ℝ | ∃ X : Fin 2 → ℝ, (∀ j, 0 ≤ X j) ∧
    p = 2 * (shiftedHill 2 1 2 (X 0) * shiftedHill (1 / 2) 1 2 (X 1))} 4 := by
  have properties :=
    shiftedHill_invariant_box regulators (fun _ => 2) (fun _ => 2) fold
      (fun _ _ => 1) (fun _ _ => 2)
      (by intro i; norm_num) (by intro i; norm_num)
      (by intro i j hj; norm_num) (by intro i j hj; norm_num)
      (by intro i j hj; dsimp [fold]; split <;> norm_num)
  have h := properties.2.2.2.2.2.1 0
  norm_num [regulators, fold, maxProduction, Fin.prod_univ_two] at h
  simpa only [Fin.forall_fin_two] using h

example (X : ℝ → Fin 2 → ℝ)
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt X
      (circuitField regulators (fun _ => 2) (fun _ => 2) fold
        (fun _ _ => 1) (fun _ _ => 2) (X t)) (Set.Ici 0) t)
    (h0 : ∀ i, X 0 i ∈ Set.Icc (1 / 2 : ℝ) 2) :
    ∀ t, 0 ≤ t → ∀ i, X t i ∈ Set.Icc (1 / 2 : ℝ) 2 := by
  have properties :=
    shiftedHill_invariant_box regulators (fun _ => 2) (fun _ => 2) fold
      (fun _ _ => 1) (fun _ _ => 2)
      (by intro i; norm_num) (by intro i; norm_num)
      (by intro i j hj; norm_num) (by intro i j hj; norm_num)
      (by intro i j hj; dsimp [fold]; split <;> norm_num)
  intro t ht
  apply (box_description (X t)).1
  exact properties.2.2.2.2.2.2.1 X hd ((box_description (X 0)).2 h0) t ht

example (X : ℝ → Fin 2 → ℝ)
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt X
      (circuitField regulators (fun _ => 2) (fun _ => 2) fold
        (fun _ _ => 1) (fun _ _ => 2) (X t)) (Set.Ici 0) t)
    (h0 : ∀ i, X 0 i = 0) (t : ℝ) (ht : 0 ≤ t) (i : Fin 2) :
    Metric.infDist (X t i) (Set.Icc (1 / 2 : ℝ) 2) ≤
      Real.exp (-2 * t) * Metric.infDist 0 (Set.Icc (1 / 2 : ℝ) 2) := by
  have properties :=
    shiftedHill_invariant_box regulators (fun _ => 2) (fun _ => 2) fold
      (fun _ _ => 1) (fun _ _ => 2)
      (by intro i; norm_num) (by intro i; norm_num)
      (by intro i j hj; norm_num) (by intro i j hj; norm_num)
      (by intro i j hj; dsimp [fold]; split <;> norm_num)
  have h := properties.2.2.2.2.2.2.2.1 X hd (fun j => by rw [h0 j]) t ht i
  norm_num [minProduction, maxProduction, regulators, fold, Fin.prod_univ_two, h0] at h
  simpa only [neg_mul] using h

example (X : ℝ → Fin 2 → ℝ)
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt X
      (circuitField regulators (fun _ => 2) (fun _ => 2) fold
        (fun _ _ => 1) (fun _ _ => 2) (X t)) (Set.Ici 0) t)
    (h0 : ∀ i, X 0 i = 3) (t : ℝ) (ht : 0 ≤ t) (i : Fin 2) :
    Metric.infDist (X t i) (Set.Icc (1 / 2 : ℝ) 2) ≤
      Real.exp (-2 * t) * Metric.infDist 3 (Set.Icc (1 / 2 : ℝ) 2) := by
  have properties :=
    shiftedHill_invariant_box regulators (fun _ => 2) (fun _ => 2) fold
      (fun _ _ => 1) (fun _ _ => 2)
      (by intro i; norm_num) (by intro i; norm_num)
      (by intro i j hj; norm_num) (by intro i j hj; norm_num)
      (by intro i j hj; dsimp [fold]; split <;> norm_num)
  have h := properties.2.2.2.2.2.2.2.1 X hd (fun j => by rw [h0 j]; norm_num) t ht i
  norm_num [minProduction, maxProduction, regulators, fold, Fin.prod_univ_two, h0] at h
  simpa only [neg_mul] using h

example (e : Fin 2 → ℝ) (he : ∀ i, 0 ≤ e i)
    (hf : circuitField regulators (fun _ => 2) (fun _ => 2) fold
      (fun _ _ => 1) (fun _ _ => 2) e = 0) :
    ∀ i, e i ∈ Set.Icc (1 / 2 : ℝ) 2 := by
  have properties :=
    shiftedHill_invariant_box regulators (fun _ => 2) (fun _ => 2) fold
      (fun _ _ => 1) (fun _ _ => 2)
      (by intro i; norm_num) (by intro i; norm_num)
      (by intro i j hj; norm_num) (by intro i j hj; norm_num)
      (by intro i j hj; dsimp [fold]; split <;> norm_num)
  exact (box_description e).1 (properties.2.2.2.2.2.2.2.2.1 e he hf)

example : ∃ e : Fin 2 → ℝ, (∀ i, e i ∈ Set.Icc (1 / 2 : ℝ) 2) ∧
    circuitField regulators (fun _ => 2) (fun _ => 2) fold
      (fun _ _ => 1) (fun _ _ => 2) e = 0 := by
  have properties :=
    shiftedHill_invariant_box regulators (fun _ => 2) (fun _ => 2) fold
      (fun _ _ => 1) (fun _ _ => 2)
      (by intro i; norm_num) (by intro i; norm_num)
      (by intro i j hj; norm_num) (by intro i j hj; norm_num)
      (by intro i j hj; dsimp [fold]; split <;> norm_num)
  obtain ⟨e, he, hf⟩ := properties.2.2.2.2.2.2.2.2.2
  exact ⟨e, (box_description e).1 he, hf⟩

example : ∃ e : Unit → ℝ, 0 < e () ∧ e () ≤ 1 ∧
    circuitField (fun _ => Finset.univ) (fun _ => 2) (fun _ => 2)
      (fun _ _ => 0) (fun _ _ => 1) (fun _ _ => 2) e = 0 := by
  have h := shiftedHill_invariant_box (ι := Unit) (fun _ => Finset.univ)
    (fun _ => 2) (fun _ => 2) (fun _ _ => 0) (fun _ _ => 1) (fun _ _ => 2)
    (by intro i; norm_num) (by intro i; norm_num)
    (by intro i j hj; norm_num) (by intro i j hj; norm_num)
    (by intro i j hj; norm_num)
  obtain ⟨e, he, hf⟩ := h.2.2.2.2.2.2.2.2.2
  have he' := he ()
  norm_num [minProduction, maxProduction] at he'
  have hne : e () ≠ 0 := by
    intro hz
    have hi := congrFun hf ()
    norm_num [circuitField, shiftedHill, MathlibExt.Biology.Dynamics.ToggleSwitch.hill, hz] at hi
  exact ⟨e, lt_of_le_of_ne he'.1 (Ne.symm hne), he'.2, hf⟩

end DomainsTest.Biology.ShiftedHillCircuit
