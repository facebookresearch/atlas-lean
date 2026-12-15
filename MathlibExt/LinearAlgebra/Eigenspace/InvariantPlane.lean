/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.FinCases

/-!
# Invariant planes for linear operators

Every linear operator on a finite-dimensional real vector space of dimension at least two has an
invariant plane. This follows from
`Module.End.exists_invariant_plane_of_irreducible_natDegree_le_two` together with Mathlib's
`Irreducible.natDegree_le_two`, the degree bound on irreducible real polynomials.

## Main results

* `Module.End.exists_invariant_plane_of_irreducible_natDegree_le_two`: an operator has an invariant
  plane when the ambient dimension is at least two and irreducible polynomials over the field have
  degree at most two.
-/

public section

open Polynomial Module

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private theorem invariant_plane_of_no_eigenvalue (T : End K V) [Nontrivial V]
    (hK : ∀ p : K[X], Irreducible p → p.natDegree ≤ 2) (h : ¬ ∃ r, T.HasEigenvalue r) :
    ∃ U : Submodule K V, U ≤ U.comap T ∧ finrank K U = 2 := by
  classical
  have hm := minpoly.ne_zero (LinearMap.isIntegral T)
  obtain ⟨p, hp, g, hg⟩ := WfDvdMonoid.exists_irreducible_factor (minpoly.not_isUnit K T) hm
  have hg₀ : g ≠ 0 := fun hz ↦ hm (by rw [hg, hz, mul_zero])
  have hpPos : 0 < p.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hp)
  have hgT : aeval T g ≠ 0 := by
    intro hz
    have hd := natDegree_le_of_dvd (minpoly.dvd K T hz) hg₀
    rw [hg, natDegree_mul hp.ne_zero hg₀] at hd
    omega
  obtain ⟨x, hx⟩ : ∃ x : V, aeval T g x ≠ 0 := by
    by_contra! hall
    exact hgT (LinearMap.ext hall)
  let v := aeval T g x
  have hv : aeval T p v = 0 := by
    change ((aeval T p * aeval T g) : End K V) x = 0
    rw [← map_mul, ← hg, minpoly.aeval, LinearMap.zero_apply]
  have h₂ : p.natDegree = 2 := by
    have hle := hK p hp
    by_contra hn
    have h₁ : p.degree = 1 := by
      rw [degree_eq_natDegree hp.ne_zero, show p.natDegree = 1 by omega]
      rfl
    apply h
    refine ⟨-p.coeff 0 / p.leadingCoeff, hasEigenvalue_of_hasEigenvector (x := v) ⟨?_, hx⟩⟩
    change v ∈ T.eigenspace (-p.coeff 0 / p.leadingCoeff)
    rw [eigenspace_aeval_polynomial_degree_1 T p h₁]
    exact hv
  let u : Fin 2 → V := ![T v, v]
  let U := Submodule.span K (Set.range u)
  have hi : LinearIndependent K u := linearIndependent_fin2.mpr ⟨hx, fun a ha ↦
    h ⟨a, hasEigenvalue_of_hasEigenvector (x := v) ⟨mem_eigenspace_iff.mpr ha.symm, hx⟩⟩⟩
  have hvU : v ∈ U := Submodule.subset_span ⟨1, rfl⟩
  have hTv : T v ∈ U := Submodule.subset_span ⟨0, rfl⟩
  have hc : p.coeff 2 ≠ 0 := by
    rw [← h₂, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hp.ne_zero
  have hrec : p.coeff 0 • v + p.coeff 1 • T v + p.coeff 2 • T (T v) = 0 := by
    rw [aeval_eq_sum_range' (n := 3) (by omega) T] at hv
    simpa [Finset.sum_range_succ, pow_two, mul_apply_eq_comp] using hv
  refine ⟨U, Submodule.span_le.mpr ?_, (finrank_span_eq_card hi).trans (Fintype.card_fin 2)⟩
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · change T (T v) ∈ U
    apply (U.smul_mem_iff hc).mp
    rw [eq_neg_of_add_eq_zero_right hrec]
    exact U.neg_mem (U.add_mem (U.smul_mem _ hvU) (U.smul_mem _ hTv))
  · exact hTv

/-- **Existence of an invariant plane.** Let $K$ be a field over which every irreducible polynomial
has degree at most two. Every endomorphism of a finite-dimensional $K$-vector space of dimension
at least two preserves a two-dimensional subspace.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
[§5B, Exercise 29, p. 153](https://linear.axler.net/LADR4e.pdf#page=167), for real or complex
vector spaces. The formulation in terms of irreducible degrees over $K$ is derived here. -/
theorem exists_invariant_plane_of_irreducible_natDegree_le_two
    (hK : ∀ p : K[X], Irreducible p → p.natDegree ≤ 2) (T : End K V) (hd : 2 ≤ finrank K V) :
    ∃ U : Submodule K V, U ≤ U.comap T ∧ finrank K U = 2 := by
  classical
  generalize hdim : finrank K V = n at hd
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    by_cases h₂ : n = 2
    · exact ⟨⊤, by simp, by simpa only [finrank_top] using hdim.trans h₂⟩
    by_cases he : ∃ r, T.HasEigenvalue r
    · obtain ⟨r, hr⟩ := he
      let E := T.eigenspace r
      by_cases hE : 2 ≤ finrank K E
      · obtain ⟨b, hb⟩ := exists_linearIndependent_of_le_finrank hE
        let S := Submodule.span K (Set.range b)
        refine ⟨S.map E.subtype, ?_, (E.finrank_map_subtype_eq S).trans
          ((finrank_span_eq_card hb).trans (Fintype.card_fin 2))⟩
        rintro _ ⟨v, hv, rfl⟩
        refine ⟨r • v, S.smul_mem _ hv, ?_⟩
        exact (mem_eigenspace_iff.mp v.property).symm
      · let A := T - r • (1 : End K V)
        have hk : finrank K A.ker = 1 := by
          have hne : E ≠ ⊥ := hr
          have hpos := Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hne)
          rw [show A.ker = E from (eigenspace_def (f := T) (μ := r)).symm]
          omega
        have hsum := A.finrank_range_add_finrank_ker
        have hR : A.range ≤ A.range.comap T := by
          rintro _ ⟨x, rfl⟩
          exact ⟨T x, by simp [A]⟩
        obtain ⟨P, hP, hdimP⟩ := ih (finrank K A.range) (by omega) (T.restrict hR) rfl (by omega)
        refine ⟨P.map A.range.subtype, ?_, (A.range.finrank_map_subtype_eq P).trans hdimP⟩
        rintro _ ⟨v, hv, rfl⟩
        exact ⟨T.restrict hR v, hP hv, rfl⟩
    · let : Nontrivial V := nontrivial_of_finrank_pos (R := K) (by omega)
      exact invariant_plane_of_no_eigenvalue T hK he

end Module.End
