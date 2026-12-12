/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.UniformlyParabolicMaximumPrinciple

/-!
# Tests for the uniformly parabolic maximum principle

For identity diffusion and zero drift, the zero reaction case bounds a heat subsolution by
any bound on its parabolic boundary. With reaction coefficient one, nonpositive boundary
data imply a nonpositive subsolution throughout the closed cylinder.
-/

@[expose] public section

open Set Topology
open MathlibExt.Analysis.PDE.HeatMaximumPrinciple
open MathlibExt.Analysis.UniformlyParabolicMaximumPrinciple

namespace MathlibExtTest.Analysis.UniformlyParabolicMaximumPrinciple

private theorem identity_principle {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    (hT : 0 < T) (hUb : Bornology.IsBounded U) (hU : IsOpen U) (hne : U.Nonempty)
    {u ut : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (k : ℝ)
    (hc : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) => u p.1 p.2)
      (Icc 0 T ×ˢ closure U))
    (hx : ∀ t ∈ Ioc 0 T, ∀ x ∈ U, ContDiffAt ℝ 2 (u t) x)
    (ht : ∀ t ∈ Ioc 0 T, ∀ x ∈ U,
      HasDerivWithinAt (fun s => u s x) (ut t x) (Iic t) t)
    (hsub : ∀ t ∈ Ioc 0 T, ∀ x ∈ U,
      ut t x - (∑ i, iteratedFDeriv ℝ 2 (u t) x
        ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]) + k * u t x ≤ 0) :
    (k = 0 → ∃ p ∈ parabolicBoundary U T,
      IsMaxOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) => u p.1 p.2)
        (Icc 0 T ×ˢ closure U) p) ∧
    (0 ≤ k → ∀ p ∈ Icc 0 T ×ˢ closure U, ∃ q ∈ parabolicBoundary U T,
      u p.1 p.2 ≤ max (u q.1 q.2) 0) := by
  classical
  have hp := weak_maximum_principle (a := fun _ _ => 1) (b := fun _ _ _ => 0)
    (c := fun _ _ => k) hT hUb hU hne hc hx ht
    (fun _ _ _ _ => Matrix.isSymm_one)
    (by
      refine ⟨1, by norm_num, ?_⟩
      intro t htm x hxm ξ
      rw [one_mul, EuclideanSpace.real_norm_sq_eq]
      simp [Matrix.one_apply, pow_two])
    (fun _ _ => continuousOn_const) (fun _ => continuousOn_const) continuousOn_const
    (by
      refine ⟨1, ?_⟩
      intro t htm x hxm i j
      by_cases h : i = j <;> simp [Matrix.one_apply, h])
    (by exact ⟨0, fun _ _ _ _ _ => by simp⟩)
    (by exact ⟨|k|, fun _ _ _ _ => le_rfl⟩)
    (by
      intro t htm x hxm
      simpa [Matrix.one_apply, sub_eq_add_neg, add_assoc] using hsub t htm x hxm)
  exact ⟨fun hk => hp.1 (fun _ _ _ _ => hk), fun hk => hp.2 (fun _ _ _ _ => hk)⟩

/-- A bound on the parabolic boundary bounds a heat subsolution on the closed cylinder. -/
theorem heat_boundary_bound {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} {T M : ℝ}
    (hT : 0 < T) (hUb : Bornology.IsBounded U) (hU : IsOpen U) (hne : U.Nonempty)
    {u ut : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hc : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) => u p.1 p.2)
      (Icc 0 T ×ˢ closure U))
    (hx : ∀ t ∈ Ioc 0 T, ∀ x ∈ U, ContDiffAt ℝ 2 (u t) x)
    (ht : ∀ t ∈ Ioc 0 T, ∀ x ∈ U,
      HasDerivWithinAt (fun s => u s x) (ut t x) (Iic t) t)
    (hsub : ∀ t ∈ Ioc 0 T, ∀ x ∈ U,
      ut t x - (∑ i, iteratedFDeriv ℝ 2 (u t) x
        ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]) ≤ 0)
    (hboundary : ∀ p ∈ parabolicBoundary U T, u p.1 p.2 ≤ M) :
    ∀ p ∈ Icc 0 T ×ˢ closure U, u p.1 p.2 ≤ M := by
  obtain ⟨q, hq, hmax⟩ := (identity_principle hT hUb hU hne 0 hc hx ht
    (by simpa using hsub)).1 rfl
  intro p hp
  exact (hmax hp).trans (hboundary q hq)

/-- Nonpositive boundary data remain nonpositive with a strictly positive reaction coefficient. -/
theorem reaction_nonpositive {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    (hT : 0 < T) (hUb : Bornology.IsBounded U) (hU : IsOpen U) (hne : U.Nonempty)
    {u ut : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hc : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) => u p.1 p.2)
      (Icc 0 T ×ˢ closure U))
    (hx : ∀ t ∈ Ioc 0 T, ∀ x ∈ U, ContDiffAt ℝ 2 (u t) x)
    (ht : ∀ t ∈ Ioc 0 T, ∀ x ∈ U,
      HasDerivWithinAt (fun s => u s x) (ut t x) (Iic t) t)
    (hsub : ∀ t ∈ Ioc 0 T, ∀ x ∈ U,
      ut t x - (∑ i, iteratedFDeriv ℝ 2 (u t) x
        ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]) + u t x ≤ 0)
    (hboundary : ∀ p ∈ parabolicBoundary U T, u p.1 p.2 ≤ 0) :
    ∀ p ∈ Icc 0 T ×ˢ closure U, u p.1 p.2 ≤ 0 := by
  intro p hp
  obtain ⟨q, hq, hbound⟩ := (identity_principle hT hUb hU hne 1 hc hx ht
    (by simpa using hsub)).2 (by norm_num) p hp
  exact hbound.trans (max_le (hboundary q hq) le_rfl)

end MathlibExtTest.Analysis.UniformlyParabolicMaximumPrinciple
