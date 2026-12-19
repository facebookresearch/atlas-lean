/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.WilsonCowanStability
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Tests for uncorrelated Wilson–Cowan stability -/

open Matrix Polynomial WantedExt.Biology.WilsonCowanStabilityWanted
open scoped ContDiff Matrix.Norms.Elementwise

noncomputable section

private theorem positiveRates (M : ℕ) : ∀ _ : Fin M, (0 : ℝ) < 1 := fun _ => zero_lt_one

private theorem smoothIdentity (M : ℕ) : ∀ _ : Fin M, ContDiff ℝ ∞ (fun x : ℝ => x) :=
  fun _ => contDiff_id

private def scalarWeights (a : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => a + 1

private def scalarField (a : ℝ) := wcField 1 (scalarWeights a) 1 0 (fun _ x => x)

private def scalarMoment (a : ℝ) := momentField 1 (scalarWeights a) 1 0 (fun _ x => x)

private abbrev scalarResult (a : ℝ) :=
  uncorrelated_stability 1 (by decide) (scalarWeights a) 1 0 (fun _ x => x)
    (positiveRates 1) (smoothIdentity 1)

private theorem scalarField_apply (a : ℝ) (ν : Fin 1 → ℝ) (i : Fin 1) :
    scalarField a ν i = a * ν i := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp [scalarField, wcField, input, scalarWeights]
  ring

private theorem scalarJacobian (a : ℝ) (ν : Fin 1 → ℝ) :
    jacobian (scalarField a) ν 0 0 = a := by
  simpa [scalarField, scalarWeights] using (scalarResult a).1 ν 0 0

-- A growing one-population solution lifts on the open positive time interval.
example : IsIntegralCurveOn
    (fun t => uncorrelated 1 (fun _ => Real.exp (2 * t))) (fun _ => scalarMoment 2)
    (Set.Ioi 0) := by
  apply (scalarResult 2).2.2.1
  intro t _
  apply hasDerivWithinAt_pi.mpr
  intro i
  change HasDerivWithinAt (fun s => Real.exp (2 * s))
    (scalarField 2 (fun _ => Real.exp (2 * t)) i) (Set.Ioi 0) t
  rw [scalarField_apply]
  have h := (Real.hasDerivAt_exp (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)
  rw [mul_comm (2 : ℝ) (Real.exp (2 * t))]
  rw [mul_one] at h
  exact h.hasDerivWithinAt

-- A nonzero diagonal correlation sees twice the scalar rate.
example : scalarMoment 2 (fun _ => 3) (.inr ⟨(0, 0), le_rfl⟩) = 12 := by
  have h := (scalarResult 2).2.1 (fun _ => 3) ⟨(0, 0), le_rfl⟩
  unfold scalarMoment
  rw [h]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Fin.sum_univ_one, correlation, dite_eq_left le_rfl]
  change jacobian (scalarField 2) _ 0 0 * 3 + 3 * jacobian (scalarField 2) _ 0 0 = 12
  norm_num [scalarJacobian]

-- A nonstationary mean state does not become an equilibrium after lifting.
example : scalarMoment 2 (uncorrelated 1 1) ≠ 0 := by
  intro he
  have h := ((scalarResult 2).2.2.2.1 1).1.mp he
  have hh : scalarField 2 1 0 = 0 := congrFun h 0
  norm_num [scalarField_apply] at hh

private theorem scalarWCPolynomial (a : ℝ) :
    characteristic (jacobian (scalarField a) 0) = X - C (a : ℂ) := by
  have ht : ((jacobian (scalarField a) 0).map Complex.ofReal).IsUpperTriangular := by
    intro i j hij
    exact (hij.ne (Subsingleton.elim _ _)).elim
  simp [characteristic, Matrix.charpoly_of_isUpperTriangular _ ht,
    scalarJacobian]

-- Varying the scalar rate tests all three equilibrium regimes and the two eigenvalue factors.
example (a : ℝ) :
    let q := characteristic (jacobian (scalarMoment a) (uncorrelated 1 0))
    scalarMoment a (uncorrelated 1 0) = 0 ∧
    (EquilibriumStable q ↔ a < 0) ∧ (EquilibriumUnstable q ↔ 0 < a) ∧
    (EquilibriumNeutral q ↔ a = 0) ∧ q = (X - C (a : ℂ)) * (X - C ((a : ℂ) + a)) := by
  have h0 : scalarField a 0 = 0 := by
    funext i
    rw [scalarField_apply, Pi.zero_apply, mul_zero]
  obtain ⟨he, hs⟩ := (scalarResult a).2.2.2.1 0
  obtain ⟨hstable, hunstable, hneutral, lam, hp, hq⟩ := hs h0
  have hp' := scalarWCPolynomial a
  rw [show characteristic (jacobian (wcField 1 (scalarWeights a) 1 0 (fun _ x => x)) 0) =
    X - C (a : ℂ) from hp'] at hstable hunstable hneutral hp
  have hroot (z : ℂ) : (X - C (a : ℂ)).IsRoot z ↔ z = (a : ℂ) := by
    simp [Polynomial.IsRoot, sub_eq_zero]
  have hlam : lam 0 = (a : ℂ) := (hroot _).mp (by rw [hp, Fin.prod_univ_one]; simp)
  have hlam' (i : Fin 1) : lam i = (a : ℂ) := (congrArg lam (Subsingleton.elim i 0)).trans hlam
  let c : CorrelationIndex 1 := ⟨(0, 0), le_rfl⟩
  have hcorr (j : CorrelationIndex 1) : j = c :=
    Subtype.ext (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  have hc : (∏ j : CorrelationIndex 1, (X - C (lam j.val.1 + lam j.val.2))) =
      X - C ((a : ℂ) + a) := by
    rw [Finset.prod_eq_single_of_mem c (Finset.mem_univ _)]
    · simp only [hlam']
    · exact fun j _ hj => (hj (hcorr j)).elim
  refine ⟨he.mpr h0, hstable.trans ?_, hunstable.trans ?_, hneutral.trans ?_, ?_⟩
  · simp [EquilibriumStable, sub_eq_zero]
  · simp [EquilibriumUnstable, sub_eq_zero]
  · simp [EquilibriumNeutral, sub_eq_zero, and_iff_right_of_imp (fun h : a = 0 => h.le)]
  · unfold scalarMoment
    rw [hq, Fin.prod_univ_one, hlam, hc]

private def rotationWeights : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 1, 1]

private def rotationField := wcField 2 rotationWeights 1 0 (fun _ x => x)

private def rotationMoment := momentField 2 rotationWeights 1 0 (fun _ x => x)

private def orbit (t : ℝ) : Fin 2 → ℝ := ![Real.cos t, Real.sin t]

private theorem rotationOrbit : IsIntegralCurve orbit (fun _ => rotationField) := by
  intro t
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · change HasDerivAt Real.cos (rotationField (orbit t) 0) t
    rw [show rotationField (orbit t) 0 = -Real.sin t by
      simp [rotationField, wcField, input, rotationWeights, orbit, Fin.sum_univ_two]]
    exact Real.hasDerivAt_cos t
  · change HasDerivAt Real.sin (rotationField (orbit t) 1) t
    rw [show rotationField (orbit t) 1 = Real.cos t by
      simp [rotationField, wcField, input, rotationWeights, orbit, Fin.sum_univ_two]]
    exact Real.hasDerivAt_sin t

-- The circular orbit has a nonzero phase tangent. Its lifted multipliers include a
-- repeated unit multiplier and its phase covariance is fixed by the mean monodromy.
example (Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (Ξ : ℝ → Matrix (MomentIndex 2) (MomentIndex 2) ℝ)
    (hΦ : IsFundamental (fun t => jacobian rotationField (orbit t)) Φ)
    (hΞ : IsFundamental (fun t => jacobian rotationMoment (uncorrelated 2 (orbit t))) Ξ) :
    let T := 2 * Real.pi
    let p := characteristic (Φ T)
    let q := characteristic (Ξ T)
    let D := Matrix.vecMulVec (rotationField (orbit 0)) (rotationField (orbit 0))
    (CycleUnstable q ↔ CycleUnstable p) ∧
    (CycleStable p → CycleNeutral q) ∧ (CycleNeutral p → CycleNeutral q) ∧
    ¬CycleStable q ∧ (∃ r : ℂ[X], q = (X - C 1) ^ 2 * r) ∧
    D.IsSymm ∧ D ≠ 0 ∧ Φ T * D * (Φ T).transpose = D := by
  have hper : Function.Periodic orbit (2 * Real.pi) := by
    intro t
    simp [orbit, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hnon : ∃ s t, orbit s ≠ orbit t := by
    refine ⟨0, Real.pi, fun h => ?_⟩
    have hh := congrFun h 0
    norm_num [orbit] at hh
  have hphase : rotationField (orbit 0) ≠ 0 := by
    intro h
    have hh := congrFun h 1
    norm_num [rotationField, wcField, input, rotationWeights, orbit, Fin.sum_univ_two] at hh
  have h := uncorrelated_stability 2 (by decide) rotationWeights 1 0 (fun _ x => x)
    (positiveRates 2) (smoothIdentity 2)
  exact h.2.2.2.2 (2 * Real.pi) orbit (by positivity) hper hnon rotationOrbit hphase Φ Ξ hΦ hΞ

-- A cycle with one phase multiplier and a contracting multiplier of one half
-- gives neutral Floquet stability in the moment model.
example (w : Matrix (Fin 2) (Fin 2) ℝ) (α I : Fin 2 → ℝ) (f : Fin 2 → ℝ → ℝ)
    (hα : ∀ i, 0 < α i) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (T : ℝ) (ν : ℝ → Fin 2 → ℝ) (hT : 0 < T) (hper : Function.Periodic ν T)
    (hnon : ∃ s t, ν s ≠ ν t) (hν : IsIntegralCurve ν (fun _ => wcField 2 w α I f))
    (hphase : wcField 2 w α I f (ν 0) ≠ 0)
    (Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (Ξ : ℝ → Matrix (MomentIndex 2) (MomentIndex 2) ℝ)
    (hΦ : IsFundamental (fun t => jacobian (wcField 2 w α I f) (ν t)) Φ)
    (hΞ : IsFundamental (fun t => jacobian (momentField 2 w α I f) (uncorrelated 2 (ν t))) Ξ)
    (hp : characteristic (Φ T) = (X - C 1) * (X - C (1 / 2 : ℂ))) :
    CycleNeutral (characteristic (Ξ T)) := by
  have h := uncorrelated_stability 2 (by decide) w α I f hα hf
  apply (h.2.2.2.2 T ν hT hper hnon hν hphase Φ Ξ hΦ hΞ).2.1
  refine ⟨X - C (1 / 2 : ℂ), hp, ?_⟩
  intro z hz
  have he : z = (1 / 2 : ℂ) := by simpa [Polynomial.IsRoot, sub_eq_zero] using hz
  rw [he, norm_div]
  norm_num

end
