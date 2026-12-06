/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.ToricDynamicalSystemsModuliIdealEqToricIdeal
import MathlibExt.RingTheory.ToricIdeal
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Logic.Relation

/-! # Tests for the moduli ideal being toric -/

namespace DomainsTest.Biology.Biophysics.ToricDynamicalSystemsModuliIdealEqToricIdeal

open MvPolynomial WantedExt.Biology.Biophysics.ToricDynamicalSystemsWanted
open MathlibExt.RingTheory.ToricIdeal MassActionGraph

/-- Two nodes with edges both ways and equal (zero) complexes. -/
private noncomputable def G0 : MassActionGraph (Fin 2) (Fin 1) where
  E := {(0, 1), (1, 0)}
  irrefl := by decide
  Y := fun _ _ => 0

private theorem G0_adj_zero_one : G0.undirected.Adj 0 1 := by
  rw [MassActionGraph.undirected, SimpleGraph.fromRel_adj]
  exact ⟨by decide, Or.inl (Or.inl rfl)⟩

private theorem G0_reachable_zero_one : G0.undirected.Reachable 0 1 :=
  SimpleGraph.Adj.reachable G0_adj_zero_one

private theorem G0_mk_eq :
    G0.undirected.connectedComponentMk 0 = G0.undirected.connectedComponentMk 1 :=
  SimpleGraph.ConnectedComponent.sound G0_reachable_zero_one

private theorem hG0 : G0.ComponentsStronglyConnected := by
  intro i j _
  fin_cases i <;> fin_cases j
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (Or.inl rfl)
  · exact Relation.ReflTransGen.single (Or.inr rfl)
  · exact Relation.ReflTransGen.refl

private theorem G0_cayley_zero_one : G0.cayley 0 = G0.cayley 1 := by
  have hY : G0.Y 0 = G0.Y 1 := rfl
  unfold MassActionGraph.cayley
  rw [G0_mk_eq, hY]

/-- The binomial `K_0 - K_1` lies in the moduli ideal. -/
example : MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1) (1 : ℚ) -
    MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 1) 1 ∈ G0.moduliIdeal := by
  have heq := moduliIdeal_eq_toricIdeal G0 hG0
  rw [heq]
  rw [monomial_sub_monomial_mem_toricIdeal_iff]
  have hu : statistic G0.cayley (Finsupp.single (0 : Fin 2) 1) = G0.cayley 0 := by
    simp only [statistic, Finsupp.linearCombination_single, one_smul]
  have hv : statistic G0.cayley (Finsupp.single (1 : Fin 2) 1) = G0.cayley 1 := by
    simp only [statistic, Finsupp.linearCombination_single, one_smul]
  rw [hu, hv]
  exact G0_cayley_zero_one

/-- The binomial `K_0 - 1` does not lie in the moduli ideal. -/
example : MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1) (1 : ℚ) -
    MvPolynomial.monomial (0 : Fin 2 →₀ ℕ) 1 ∉ G0.moduliIdeal := by
  have heq := moduliIdeal_eq_toricIdeal G0 hG0
  rw [heq]
  rw [monomial_sub_monomial_mem_toricIdeal_iff]
  have hu : statistic G0.cayley (Finsupp.single (0 : Fin 2) 1) = G0.cayley 0 := by
    simp only [statistic, Finsupp.linearCombination_single, one_smul]
  have hv : statistic G0.cayley (0 : Fin 2 →₀ ℕ) = 0 := map_zero _
  rw [hu, hv]
  have hne : G0.cayley 0 ≠ 0 := by
    unfold MassActionGraph.cayley
    have hY : Finsupp.equivFunOnFinite.symm (G0.Y 0) = (0 : Fin 1 →₀ ℕ) := by
      apply Finsupp.ext
      intro s
      simp only [Finsupp.coe_equivFunOnFinite_symm]
      rfl
    rw [hY, Finsupp.mapDomain_zero, zero_add]
    exact Finsupp.single_ne_zero.mpr (by decide : (1 : ℕ) ≠ 0)
  exact hne

/-- Five nodes in two bidirectional components with distinct nonzero complexes. -/
private noncomputable def G1 : MassActionGraph (Fin 5) (Fin 2) where
  E := {(0, 1), (1, 0), (1, 2), (2, 1), (2, 0), (0, 2), (3, 4), (4, 3)}
  irrefl := by decide
  Y := ![![1, 1], ![2, 0], ![0, 2], ![3, 0], ![6, 0]]

private theorem G1_E : G1.E
    = {(0, 1), (1, 0), (1, 2), (2, 1), (2, 0), (0, 2), (3, 4), (4, 3)} := rfl

private theorem G1_adj_zero_one : G1.undirected.Adj 0 1 := by
  rw [MassActionGraph.undirected, SimpleGraph.fromRel_adj, G1_E]
  exact ⟨by decide, Or.inl (by decide)⟩

private theorem G1_adj_one_two : G1.undirected.Adj 1 2 := by
  rw [MassActionGraph.undirected, SimpleGraph.fromRel_adj, G1_E]
  exact ⟨by decide, Or.inl (by decide)⟩

private theorem G1_adj_three_four : G1.undirected.Adj 3 4 := by
  rw [MassActionGraph.undirected, SimpleGraph.fromRel_adj, G1_E]
  exact ⟨by decide, Or.inl (by decide)⟩

private theorem G1_mk_zero_one :
    G1.undirected.connectedComponentMk 0 = G1.undirected.connectedComponentMk 1 :=
  SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable G1_adj_zero_one)

private theorem G1_mk_one_two :
    G1.undirected.connectedComponentMk 1 = G1.undirected.connectedComponentMk 2 :=
  SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable G1_adj_one_two)

private theorem G1_mk_zero_two :
    G1.undirected.connectedComponentMk 0 = G1.undirected.connectedComponentMk 2 :=
  G1_mk_zero_one.trans G1_mk_one_two

private theorem G1_mk_three_four :
    G1.undirected.connectedComponentMk 3 = G1.undirected.connectedComponentMk 4 :=
  SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable G1_adj_three_four)

/-- Every undirected edge is a directed edge, hence a directed path. -/
private theorem G1_adj_path (a b : Fin 5) (h : G1.undirected.Adj a b) :
    Relation.ReflTransGen (fun x y => (x, y) ∈ G1.E) a b := by
  fin_cases a <;> fin_cases b <;>
    rw [MassActionGraph.undirected, SimpleGraph.fromRel_adj, G1_E] at h
  all_goals
    first
    | exact absurd h (by decide)
    | exact Relation.ReflTransGen.single (by rw [G1_E]; decide)

private theorem hG1 : G1.ComponentsStronglyConnected := by
  intro i j h
  rw [MassActionGraph.Linked, MassActionGraph.undirected,
    SimpleGraph.reachable_iff_reflTransGen] at h
  refine Relation.ReflTransGen.head_induction_on h ?_ ?_
  · exact Relation.ReflTransGen.refl
  · intro a c hadj _ ih
    exact (G1_adj_path a c hadj).trans ih

/-- The species part of a Cayley column vanishes on component coordinates. -/
private theorem G1_mapDomain_inr (e : Fin 2 →₀ ℕ)
    (C : G1.undirected.ConnectedComponent) :
    (e.mapDomain (Sum.inl : Fin 2 → Fin 2 ⊕ G1.undirected.ConnectedComponent))
      (Sum.inr C) = 0 :=
  Finsupp.mapDomain_of_notMem_range e _
    (fun ⟨_, ha⟩ => absurd ha Sum.inl_ne_inr)

/-- The binomial `K_0 ^ 2 - K_1 * K_2` lies in the moduli ideal: both sides have species
statistic `(2, 2)` and count `2` over the first component. -/
example : MvPolynomial.monomial (Finsupp.single (0 : Fin 5) 2) (1 : ℚ) -
    MvPolynomial.monomial
      (Finsupp.single (1 : Fin 5) 1 + Finsupp.single 2 1) 1 ∈ G1.moduliIdeal := by
  have heq := moduliIdeal_eq_toricIdeal G1 hG1
  rw [heq, monomial_sub_monomial_mem_toricIdeal_iff]
  simp only [statistic, Finsupp.linearCombination_single, map_add, one_smul]
  ext x
  rcases x with s | C
  · simp only [MassActionGraph.cayley, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
      Finsupp.single_eq_of_ne Sum.inl_ne_inr, add_zero,
      Finsupp.coe_equivFunOnFinite_symm]
    fin_cases s <;> decide
  · simp only [MassActionGraph.cayley, Finsupp.add_apply, Finsupp.smul_apply,
      G1_mapDomain_inr, zero_add]
    rw [← G1_mk_zero_one, ← G1_mk_zero_two, two_smul]

/-- The binomial `K_4 - K_3 ^ 2` is excluded only by the component coordinate: both sides
have species statistic `(6, 0)`, but count `1` versus `2` over the second component. -/
example : MvPolynomial.monomial (Finsupp.single (4 : Fin 5) 1) (1 : ℚ) -
    MvPolynomial.monomial (Finsupp.single (3 : Fin 5) 2) 1 ∉ G1.moduliIdeal := by
  have heq := moduliIdeal_eq_toricIdeal G1 hG1
  rw [heq, monomial_sub_monomial_mem_toricIdeal_iff]
  intro hcon
  have hC := congrArg
    (fun w => w (Sum.inr (G1.undirected.connectedComponentMk 4))) hcon
  simp only [statistic, Finsupp.linearCombination_single, one_smul] at hC
  simp only [MassActionGraph.cayley, Finsupp.add_apply, Finsupp.smul_apply,
    G1_mapDomain_inr, zero_add] at hC
  rw [G1_mk_three_four] at hC
  simp only [Finsupp.single_eq_same] at hC
  exact absurd hC (by decide)

/-- The binomial `K_0 - K_1` is excluded only by a species coordinate: both sides count `1`
over the first component, but the species statistics `(1, 1)` and `(2, 0)` differ. -/
example : MvPolynomial.monomial (Finsupp.single (0 : Fin 5) 1) (1 : ℚ) -
    MvPolynomial.monomial (Finsupp.single (1 : Fin 5) 1) 1 ∉ G1.moduliIdeal := by
  have heq := moduliIdeal_eq_toricIdeal G1 hG1
  rw [heq, monomial_sub_monomial_mem_toricIdeal_iff]
  intro hcon
  have h0 := congrArg (fun w => w (Sum.inl (0 : Fin 2))) hcon
  simp only [statistic, Finsupp.linearCombination_single, one_smul] at h0
  simp only [MassActionGraph.cayley, Finsupp.add_apply,
    Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
    Finsupp.single_eq_of_ne Sum.inl_ne_inr, add_zero,
    Finsupp.coe_equivFunOnFinite_symm] at h0
  exact absurd h0 (by decide)

end DomainsTest.Biology.Biophysics.ToricDynamicalSystemsModuliIdealEqToricIdeal
