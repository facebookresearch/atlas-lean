/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.LatticeGasIsingCorrespondence
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Tests of the lattice gas and Ising model correspondence

These corollaries of `WantedExt.StatisticalMechanics.latticeGas_ising_correspondence` exercise
a two-site interacting regular graph at positive and negative coupling, zero and nonzero
uniform field, and zero coupling. A three-site path exercises unequal degrees and fields.

## Main results

`PhyslibExtTest.CondensedMatter.LatticeGasIsingCorrespondence.pair_partition` identifies
the symmetric two-site gas with the unit-coupling zero-field Ising partition function.
-/

public section

open scoped BigOperators

namespace PhyslibExtTest.CondensedMatter.LatticeGasIsingCorrespondence

open WantedExt.StatisticalMechanics

private lemma pair_regular : (⊤ : SimpleGraph (Fin 2)).IsRegularOfDegree 1 := by
  simpa using (SimpleGraph.IsRegularOfDegree.top (V := Fin 2))

private lemma pair_edges : (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 := by
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  decide

/-- `PhyslibExtTest.CondensedMatter.LatticeGasIsingCorrespondence.pair_partition` gives the
partition function of the interacting two-site gas at its zero-field chemical potential. -/
theorem pair_partition : grandPartition (⊤ : SimpleGraph (Fin 2)) 1 4 (-2) =
    Real.exp (-1) * StatMech.Ising.isingZ (⊤ : SimpleGraph (Fin 2)) 1 0 := by
  have h := latticeGas_ising_correspondence (⊤ : SimpleGraph (Fin 2))
    inferInstance 4 (-2) 1 (by norm_num)
  have hr := h.2.2 1 pair_regular
  have hz := (hr.2.2.2.2 (by norm_num)).2.2
  rw [pair_edges] at hz
  norm_num only [Fintype.card_fin] at hz ⊢
  exact hz

example : grandPartition (⊤ : SimpleGraph (Fin 2)) 1 (-4) 0 =
    Real.exp (-1) * StatMech.Ising.isingZ (⊤ : SimpleGraph (Fin 2)) (-1) 1 := by
  have h := latticeGas_ising_correspondence (⊤ : SimpleGraph (Fin 2))
    inferInstance (-4) 0 1 (by norm_num)
  have hr := h.2.2 1 pair_regular
  have hz := (hr.2.2.2.2 (by norm_num)).2.2
  rw [pair_edges] at hz
  norm_num only [Fintype.card_fin] at hz ⊢
  exact hz

example : grandPartition (⊤ : SimpleGraph (Fin 2)) 1 0 2 =
    Real.exp 2 * isingZGeneral (⊤ : SimpleGraph (Fin 2)) 1 0 (fun _ => 1) := by
  have h := (latticeGas_ising_correspondence (⊤ : SimpleGraph (Fin 2))
    inferInstance 0 2 1 (by norm_num)).1
  convert h using 1
  norm_num

example (μ : ℝ) : μ / 2 + (1 : ℝ) * 4 / 4 = 0 ↔ μ = -2 := by
  have h := latticeGas_ising_correspondence (⊤ : SimpleGraph (Fin 2))
    inferInstance 4 μ 1 (by norm_num)
  have hf := (h.2.2 1 pair_regular).2.1
  norm_num only at hf ⊢
  exact hf

example (s : StatMech.ConfigSpace (Fin 2)) :
    isingHamilGeneral (⊤ : SimpleGraph (Fin 2)) (-1) (fun _ => -1) s =
      -StatMech.Ising.hamiltonian (⊤ : SimpleGraph (Fin 2)) 1 s := by
  have h := latticeGas_ising_correspondence (⊤ : SimpleGraph (Fin 2))
    inferInstance (-4) 0 1 (by norm_num)
  have hh := ((h.2.2 1 pair_regular).2.2.2.2 (by norm_num)).1 s
  convert hh using 1 <;> norm_num

example : Real.log (grandPartition (⊤ : SimpleGraph (Fin 2)) 1 4 (-2)) / 2 =
    -(1 : ℝ) / 2 + Real.log (isingZGeneral (⊤ : SimpleGraph (Fin 2)) 1 1 (fun _ => 0)) / 2 := by
  have h := latticeGas_ising_correspondence (⊤ : SimpleGraph (Fin 2))
    inferInstance 4 (-2) 1 (by norm_num)
  have hp := (h.2.2 1 pair_regular).2.2.1
  norm_num only [pair_regular.degree_eq, Fintype.card_fin] at hp
  convert hp using 1 <;> ring

example : (∑ x : Fin 2, ∑ s : StatMech.ConfigSpace (Fin 2),
      grandProb (⊤ : SimpleGraph (Fin 2)) 1 4 (-2) s * occ s x) =
    1 + (∑ x : Fin 2, ∑ s : StatMech.ConfigSpace (Fin 2),
      isingProbGeneral (⊤ : SimpleGraph (Fin 2)) 1 1 (fun _ => 0) s *
        StatMech.Ising.spin s x) / 2 := by
  have h := latticeGas_ising_correspondence (⊤ : SimpleGraph (Fin 2))
    inferInstance 4 (-2) 1 (by norm_num)
  have hd := (h.2.2 1 pair_regular).2.2.2.1
  norm_num only [pair_regular.degree_eq, Fintype.card_fin] at hd
  linarith

example (s : StatMech.ConfigSpace (Fin 2)) :
    grandProb (⊤ : SimpleGraph (Fin 2)) 1 4 (-2) s =
      isingProbGeneral (⊤ : SimpleGraph (Fin 2)) 1 1 (fun _ => 0) s := by
  convert
    (latticeGas_ising_correspondence (⊤ : SimpleGraph (Fin 2))
      inferInstance 4 (-2) 1 (by norm_num)).2.1.2.1 s using 1
  norm_num [pair_regular.degree_eq]

example (x : Fin 2) :
    (∑ s : StatMech.ConfigSpace (Fin 2), grandProb (⊤ : SimpleGraph (Fin 2)) 1 4 (-2) s *
      occ s x) = (1 + ∑ s : StatMech.ConfigSpace (Fin 2),
      isingProbGeneral (⊤ : SimpleGraph (Fin 2)) 1 1 (fun _ => 0) s *
        StatMech.Ising.spin s x) / 2 := by
  convert
    (latticeGas_ising_correspondence (⊤ : SimpleGraph (Fin 2))
      inferInstance 4 (-2) 1 (by norm_num)).2.1.2.2.1 x using 1
  norm_num [pair_regular.degree_eq]

example :
    (∑ s : StatMech.ConfigSpace (Fin 2), grandProb (⊤ : SimpleGraph (Fin 2)) 1 4 (-2) s *
      (occ s 0 * occ s 1)) -
      (∑ s : StatMech.ConfigSpace (Fin 2), grandProb (⊤ : SimpleGraph (Fin 2)) 1 4 (-2) s *
        occ s 0) *
      (∑ s : StatMech.ConfigSpace (Fin 2), grandProb (⊤ : SimpleGraph (Fin 2)) 1 4 (-2) s *
        occ s 1) =
    ((∑ s : StatMech.ConfigSpace (Fin 2),
      isingProbGeneral (⊤ : SimpleGraph (Fin 2)) 1 1 (fun _ => 0) s *
        (StatMech.Ising.spin s 0 * StatMech.Ising.spin s 1)) -
      (∑ s : StatMech.ConfigSpace (Fin 2),
        isingProbGeneral (⊤ : SimpleGraph (Fin 2)) 1 1 (fun _ => 0) s *
          StatMech.Ising.spin s 0) *
      (∑ s : StatMech.ConfigSpace (Fin 2),
        isingProbGeneral (⊤ : SimpleGraph (Fin 2)) 1 1 (fun _ => 0) s *
          StatMech.Ising.spin s 1)) / 4 := by
  have h := (latticeGas_ising_correspondence (⊤ : SimpleGraph (Fin 2))
    inferInstance 4 (-2) 1 (by norm_num)).2.1.2.2.2 0 1
  norm_num only [pair_regular.degree_eq] at h
  convert h using 1
  ring

private def path : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel (fun x y => x.val + 1 = y.val ∨ y.val + 1 = x.val)

private instance : DecidableRel path.Adj := inferInstanceAs (DecidableRel
  (SimpleGraph.fromRel (fun x y : Fin 3 => x.val + 1 = y.val ∨ y.val + 1 = x.val)).Adj)

example : path.degree 0 = 1 ∧ path.degree 1 = 2 ∧ path.degree 2 = 1 := by decide

example : (fun x : Fin 3 => (2 : ℝ) / 2 + 4 * (path.degree x : ℝ) / 4) 0 = 2 ∧
    (fun x : Fin 3 => (2 : ℝ) / 2 + 4 * (path.degree x : ℝ) / 4) 1 = 3 := by
  have h0 : path.degree 0 = 1 := by decide
  have h1 : path.degree 1 = 2 := by decide
  norm_num [h0, h1]

example (s : StatMech.ConfigSpace (Fin 3)) : grandProb path 1 4 2 s =
    isingProbGeneral path 1 1 (fun x => 1 + (path.degree x : ℝ)) s := by
  simpa using (latticeGas_ising_correspondence path inferInstance 4 2 1
    (by norm_num)).2.1.2.1 s

end PhyslibExtTest.CondensedMatter.LatticeGasIsingCorrespondence
