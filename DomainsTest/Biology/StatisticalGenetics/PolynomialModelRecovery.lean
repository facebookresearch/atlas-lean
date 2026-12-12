/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.PolynomialModelRecovery
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.NormNum

/-!
# Tests for polynomial model recovery

Over `ZMod 2` in two variables, the three nonzero points form optimal data for the
fundamental monomial basis. One, two, and four terms give recovery probabilities
`3 / 4`, `1 / 2`, and `0`, respectively.

Sources: Edgar Delgado-Eckert, "Reverse Engineering Time Discrete Finite Dynamical Systems:
A Feasible Undertaking?", PLoS ONE 4 (2009), e4939,
https://doi.org/10.1371/journal.pone.0004939; preprint (2007), Section 3,
https://doi.org/10.48550/arXiv.0706.3234.
-/

namespace DomainsTest.Biology.PolynomialModelRecovery

open scoped BigOperators
open WantedExt.Biology.PolynomialModelRecoveryWanted

private abbrev K := ZMod 2
private abbrev A := Fin 2 → K
private abbrev I := Fin 2 → Fin 2

private def monomial (x : A) (α : I) : K := ∏ i : Fin 2, x i ^ (α i).val

private def evaluationTransform : (I → K) →ₗ[K] (I → K) where
  toFun c x := ∑ α : I, c α * monomial x α
  map_add' c d := by funext x; simp [add_mul, Finset.sum_add_distrib]
  map_smul' k c := by funext x; simp [mul_assoc, Finset.mul_sum]

private theorem transform_involutive : Function.Involutive evaluationTransform := by
  change ∀ c, evaluationTransform (evaluationTransform c) = c
  decide

private def coefficientEquiv : (A → K) ≃ₗ[K] (I → K) where
  toFun := evaluationTransform
  invFun := evaluationTransform
  left_inv := transform_involutive
  right_inv := transform_involutive
  map_add' := evaluationTransform.map_add
  map_smul' := evaluationTransform.map_smul

private noncomputable def fundamentalBasis : Module.Basis I K (A → K) :=
  Module.Basis.ofEquivFun coefficientEquiv

private theorem fundamentalBasis_monomial (α : I) (x : A) :
    fundamentalBasis α x = ∏ i : Fin 2, x i ^ (α i).val := by
  classical
  change (Module.Basis.ofEquivFun coefficientEquiv : I → A → K) α x = _
  rw [Module.Basis.coe_ofEquivFun]
  change evaluationTransform (Pi.single α 1) x = _
  simp [evaluationTransform, monomial, Pi.single_apply]

private def observations : Fin 3 → A := ![![0, 1], ![1, 0], ![1, 1]]

private theorem observations_injective : Function.Injective observations := by
  change ∀ i j, observations i = observations j → i = j
  decide

private theorem observations_cover : ∀ x : A, x ≠ 0 → ∃ i, observations i = x := by
  decide

private theorem kernel_function (g : A → K)
    (hg : g ∈ (evaluationMap K A observations).ker) : g = Pi.single 0 (g 0) := by
  classical
  funext x
  by_cases hx : x = 0
  · simp [hx]
  · obtain ⟨i, rfl⟩ := observations_cover x hx
    have hi := congrFun (LinearMap.mem_ker.mp hg) i
    simpa [evaluationMap, Pi.single_apply, hx] using hi

private theorem kernel_coefficients (g : A → K)
    (hg : g ∈ (evaluationMap K A observations).ker) (α : I) :
    fundamentalBasis.repr g α = g 0 := by
  classical
  rw [kernel_function g hg]
  change (Module.Basis.ofEquivFun coefficientEquiv).repr (Pi.single 0 (g 0)) α = _
  rw [Module.Basis.ofEquivFun_repr_apply]
  change evaluationTransform (Pi.single 0 (g 0)) α = _
  have hm : monomial α 0 = 1 := (by decide : ∀ β : I, monomial β 0 = 1) α
  simp [evaluationTransform, Pi.single_apply, hm]

private theorem observations_optimal : IsOptimal fundamentalBasis observations := by
  classical
  intro S hS
  have hrange : fundamentalBasis '' (S : Set I) =
      Set.range (fun α : S => fundamentalBasis α.val) := by
    ext g
    simp
  have hspan : Module.finrank K (selectedSpan fundamentalBasis S) = 3 := by
    rw [selectedSpan, hrange]
    calc
      _ = Fintype.card S := finrank_span_eq_card
        (fundamentalBasis.linearIndependent.comp Subtype.val Subtype.val_injective)
      _ = 3 := by rw [Fintype.card_coe, hS]
  have hker : Module.finrank K (evaluationMap K A observations).ker = 1 := by
    have hs : Function.Surjective (evaluationMap K A observations) :=
      observations_injective.surjective_comp_right
    have h := (evaluationMap K A observations).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_pi, Fintype.card_fin,
      Module.finrank_pi] at h
    norm_num [A, K] at h
    omega
  apply (Submodule.isCompl_iff_disjoint _ _ ?_).mpr
  · rw [Submodule.disjoint_def]
    intro g hg hk
    have hs : (fundamentalBasis.repr g).support ⊆ S := fundamentalBasis.mem_span_image.mp hg
    have hex : ∃ α : I, α ∉ S := by
      by_contra h
      have heq : S = Finset.univ := Finset.eq_univ_iff_forall.mpr (by simpa using h)
      rw [heq] at hS
      norm_num [I] at hS
    obtain ⟨α, hα⟩ := hex
    have hz : fundamentalBasis.repr g α = 0 :=
      Finsupp.notMem_support_iff.mp (fun h => hα (hs h))
    rw [kernel_coefficients g hk α] at hz
    rw [kernel_function g hk, hz]
    simp
  · rw [hspan, hker, Module.finrank_pi]
    norm_num [A, K]

example : recoveryProbability fundamentalBasis observations observations_optimal
    (fundamentalBasis 0) = 3 / 4 := by
  classical
  have ht : (fundamentalBasis.repr (fundamentalBasis 0)).support.card = 1 := by
    simp
  have h := probability_recovering_polynomial_model K 2 3 1 fundamentalBasis
    fundamentalBasis_monomial observations observations_injective (by decide)
    observations_optimal (fundamentalBasis 0) (fundamentalBasis.ne_zero _) ht
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hs, _, _⟩ := h
  have hs' := hs rfl
  change recoveryProbability fundamentalBasis observations observations_optimal
    (fundamentalBasis 0) = 3 / 4 at hs'
  exact hs'

example : recoveryProbability fundamentalBasis observations observations_optimal
    (fundamentalBasis 0 + fundamentalBasis 1) = 1 / 2 := by
  classical
  have hneq : (0 : I) ≠ 1 := by decide
  have hf : fundamentalBasis 0 + fundamentalBasis 1 ≠ 0 := by
    intro h
    have hc := congrArg (fun g => fundamentalBasis.repr g (0 : I)) h
    simp [hneq] at hc
  have ht : (fundamentalBasis.repr (fundamentalBasis 0 + fundamentalBasis 1)).support.card =
      2 := by
    rw [map_add, Module.Basis.repr_self, Module.Basis.repr_self]
    rw [Finsupp.support_single_add_single hneq one_ne_zero one_ne_zero]
    simp [hneq]
  have h := probability_recovering_polynomial_model K 2 3 2 fundamentalBasis
    fundamentalBasis_monomial observations observations_injective (by decide)
    observations_optimal (fundamentalBasis 0 + fundamentalBasis 1) hf ht
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hp, _, _, _, _, _, _⟩ := h
  norm_num at hp
  exact hp

private def fourTerm (x : A) : K := if x = 0 then 1 else 0

example : recoveryProbability fundamentalBasis observations observations_optimal fourTerm =
    0 := by
  classical
  have hk : fourTerm ∈ (evaluationMap K A observations).ker := by
    rw [LinearMap.mem_ker]
    funext i
    exact (by decide : ∀ j, fourTerm (observations j) = 0) i
  have hf : fourTerm ≠ 0 := by
    intro h
    have hc := congrFun h 0
    simp [fourTerm] at hc
  have ht : (fundamentalBasis.repr fourTerm).support.card = 4 := by
    have hs : (fundamentalBasis.repr fourTerm).support = Finset.univ := by
      ext α
      simp [Finsupp.mem_support_iff, kernel_coefficients fourTerm hk α, fourTerm]
    rw [hs]
    norm_num [I]
  have h := probability_recovering_polynomial_model K 2 3 4 fundamentalBasis
    fundamentalBasis_monomial observations observations_injective (by decide)
    observations_optimal fourTerm hf ht
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hz, _, _, _, _, _⟩ := h
  exact hz (by decide)

end DomainsTest.Biology.PolynomialModelRecovery
