/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.CompactOperatorSingularValueExpansion

/-!
# Tests for compact singular value expansions

The scalar operator on the real line has rank one and singular value two.
An injective compact operator on an infinite-dimensional real Hilbert space has
an infinite singular expansion whose right vectors span a dense subspace.
-/

namespace MathlibExtTest.Analysis.CompactOperatorSingularValueExpansion

open Filter Topology
open MathlibExt.Analysis.InnerProductSpace.CompactOperatorSingularValueExpansion

/-- The scalar operator on the real line has a rank-one expansion with singular value two. -/
public theorem scalar_operator_expansion :
    ∃ v u : Fin 1 → ℝ, Orthonormal ℝ v ∧ Orthonormal ℝ u ∧
      (∀ x : ℝ, HasSum (fun i => (2 * inner ℝ x (v i)) • u i) (2 * x)) ∧
      ∀ i, 2 * v i = (2 : ℝ) • u i := by
  let A : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hrange : LinearMap.range A.toLinearMap = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro y
    refine ⟨y / 2, ?_⟩
    change 2 * (y / 2) = y
    exact mul_div_cancel₀ y two_ne_zero
  have hdim : Module.finrank ℝ (LinearMap.range A.toLinearMap) = 1 := by
    rw [hrange]
    simp
  have hc : IsCompactOperator (A : ℝ → ℝ) :=
    isCompactOperator_of_locallyCompactSpace_dom A
  rcases exists_singular_value_expansion A hc with
    ⟨N, s, v, u, _, hN, hv, hu, hs, _, hsum, hAv, _⟩ | ⟨s, v, u, hinf, _⟩
  · have hN' : N = 1 := hN.symm.trans hdim
    clear hN
    subst N
    have htwo : ∀ i, s i = 2 := by
      intro i
      have h := congrArg norm (hAv i)
      simpa [A, norm_smul, hv.norm_eq_one i, hu.norm_eq_one i,
        Real.norm_of_nonneg (le_of_lt (hs i))] using h.symm
    refine ⟨v, u, hv, hu, ?_, ?_⟩
    · intro x
      simpa only [htwo, A, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul] using hsum x
    · intro i
      simpa only [htwo, A, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul] using hAv i
  · exact (hinf inferInstance).elim

/-- Injectivity gives a dense right singular family in the infinite-dimensional case. -/
public theorem injective_infinite_expansion
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →L[ℝ] H) (hA : IsCompactOperator (A : H → H))
    (hinj : Function.Injective A) (hinfinite : ¬ FiniteDimensional ℝ H) :
    ∃ (s : ℕ → ℝ) (v u : ℕ → H),
      Orthonormal ℝ v ∧ Orthonormal ℝ u ∧ (∀ i, 0 < s i) ∧ Antitone s ∧
      Tendsto s atTop (𝓝 0) ∧
      (∀ x : H, HasSum (fun i => (s i * inner ℝ x (v i)) • u i) (A x)) ∧
      (Submodule.span ℝ (Set.range v)).topologicalClosure = ⊤ := by
  have hrange : ¬ FiniteDimensional ℝ (LinearMap.range A.toLinearMap) := by
    intro hfin
    apply hinfinite
    exact FiniteDimensional.of_injective A.toLinearMap.rangeRestrict
      (fun x y h => hinj (congrArg Subtype.val h))
  rcases exists_singular_value_expansion A hA with
    ⟨N, s, v, u, hfin, _⟩ | ⟨s, v, u, _, hv, hu, hs, ha, ht, hsum, _, _, hspan, _⟩
  · exact (hrange hfin).elim
  · refine ⟨s, v, u, hv, hu, hs, ha, ht, hsum, ?_⟩
    simp only [hspan, LinearMap.ker_eq_bot.mpr hinj, Submodule.bot_orthogonal_eq_top]

end MathlibExtTest.Analysis.CompactOperatorSingularValueExpansion
