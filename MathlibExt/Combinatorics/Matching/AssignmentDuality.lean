/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Int.Notation

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Tactic.Ring.RingNF

/-!
# Integral assignment duality

Maximize the sum of the integer potentials and apply Hall's marriage theorem to
the allowed edges on which the dual inequalities are tight. For a complete
matrix of nonnegative integer costs on `Fin n`, casting the certificate to
rational numbers gives the inputs to Atlas's `assignment_optimal_of_dual`.

This proof is promoted from the private lemma `integer_assignment_dual` in this repository's
FormalizedPapers formalization of J. A. Grochow's *Monotone Projection Lower Bounds from
Extended Formulation Lower Bounds* (arXiv:1510.08417v4). The formalization uses the lemma
to derive assignment cuts in its proof of the paper's Theorem 4.2.
-/

open scoped BigOperators

namespace Equiv.Perm

/-- Nonnegative integer costs on allowed pairs admit integer dual potentials and a tight
allowed permutation, provided some allowed permutation exists.

The nonnegativity hypothesis comes from the source and can be removed mathematically
by shifting all costs by a constant. -/
public theorem exists_int_assignment_dual {ι : Type*} [Finite ι]
    (allowed : ι → ι → Prop) (cost : ι → ι → ℤ)
    (hcost : ∀ i j, allowed i j → 0 ≤ cost i j)
    (hmatch : ∃ σ : Equiv.Perm ι, ∀ i, allowed i (σ i)) :
    ∃ (u v : ι → ℤ) (σ : Equiv.Perm ι),
      (∀ i j, allowed i j → u i + v j ≤ cost i j) ∧
      (∀ i, allowed i (σ i) ∧ u i + v (σ i) = cost i (σ i)) := by
  classical
  let _ := Fintype.ofFinite ι
  let feasible : (ι → ℤ) → (ι → ℤ) → Prop :=
    fun u v => ∀ i j, allowed i j → u i + v j ≤ cost i j
  let value : (ι → ℤ) → (ι → ℤ) → ℤ := fun u v => ∑ i, u i + ∑ j, v j
  have hbound : ∃ b : ℤ, ∀ z : ℤ,
      (∃ u v, feasible u v ∧ value u v = z) → z ≤ b := by
    obtain ⟨σ, hσ⟩ := hmatch
    refine ⟨∑ i, cost i (σ i), ?_⟩
    rintro z ⟨u, v, huv, rfl⟩
    calc
      value u v = ∑ i, (u i + v (σ i)) := by
        simp only [value, Finset.sum_add_distrib, Equiv.sum_comp]
      _ ≤ ∑ i, cost i (σ i) := Finset.sum_le_sum fun i _ => huv i (σ i) (hσ i)
  have hnonempty : ∃ z : ℤ, ∃ u v, feasible u v ∧ value u v = z := by
    refine ⟨0, fun _ => 0, fun _ => 0, ?_, ?_⟩
    · intro i j hij
      simpa only [zero_add] using hcost i j hij
    · simp [value]
  obtain ⟨z, ⟨u, v, huv, huvz⟩, hz⟩ := Int.exists_greatest_of_bdd hbound hnonempty
  let neighbors : ι → Finset ι := fun i =>
    Finset.univ.filter (fun j => allowed i j ∧ u i + v j = cost i j)
  have hall : ∀ s : Finset ι, s.card ≤ (s.biUnion neighbors).card := by
    intro s
    by_contra hs
    let t := s.biUnion neighbors
    have hcard : t.card < s.card := Nat.lt_of_not_ge hs
    let u' : ι → ℤ := fun i => u i + if i ∈ s then 1 else 0
    let v' : ι → ℤ := fun j => v j - if j ∈ t then 1 else 0
    have huv' : feasible u' v' := by
      intro i j hij
      have hij' := huv i j hij
      by_cases hi : i ∈ s <;> by_cases hj : j ∈ t
      · simp only [u', v', hi, hj, ite_true]
        omega
      · have hne : u i + v j ≠ cost i j := by
          intro heq
          apply hj
          exact Finset.mem_biUnion.mpr
            ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij, heq⟩⟩
        simp only [u', v', hi, hj, ite_true, ite_false, sub_zero]
        omega
      · simp only [u', v', hi, hj, ite_true, ite_false, add_zero]
        omega
      · simpa only [u', v', hi, hj, ite_false, add_zero, sub_zero] using hij'
    have hval : value u' v' = value u v + (s.card : ℤ) - (t.card : ℤ) := by
      simp only [value, u', v', Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
      ring
    have hmax := hz (value u' v') ⟨u', v', huv', rfl⟩
    rw [hval, huvz] at hmax
    have hcard' : (t.card : ℤ) < s.card := Int.ofNat_lt.mpr hcard
    omega
  obtain ⟨f, hf, hfn⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' neighbors).mp hall
  let σ : Equiv.Perm ι := Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩
  refine ⟨u, v, σ, huv, ?_⟩
  intro i
  exact (Finset.mem_filter.mp (hfn i)).2

end Equiv.Perm
