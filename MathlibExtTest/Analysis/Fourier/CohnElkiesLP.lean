/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.CohnElkiesLP

/-!
# Cohn–Elkies linear programming bound: API checks

Consumers with the exact binders of the public statements, boundary cases, and an axiom audit
of every public declaration.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Fourier.CohnElkiesLP

open MathlibExt.Analysis.Fourier.CohnElkiesLP MathlibExt.Geometry.SpherePackingDensityFourWanted
open scoped FourierTransform InnerProductSpace SchwartzMap

noncomputable section

/-- The identity lattice `ℤ^ι` has covolume one. -/
example {ι : Type*} [Fintype ι] :
    latticeDet (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ ι)) = 1 :=
  latticeDet_refl

/-- The general-lattice Poisson formula at the identity lattice has prefactor one. -/
example {ι : Type*} [Fintype ι] (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) (x : EuclideanSpace ℝ ι) :
    ∑' n : ι → ℤ, f (x + intPt n) =
      ∑' m : ι → ℤ, 𝓕 (⇑f) (dualMap (ContinuousLinearEquiv.refl ℝ _) (intPt m)) *
        (𝐞 ⟪dualMap (ContinuousLinearEquiv.refl ℝ _) (intPt m), x⟫_ℝ : ℂ) := by
  have h := tsum_eq_tsum_fourier_lattice (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ ι)) f x
  have h1 := latticeDet_refl (ι := ι)
  rw [h1] at h
  simpa using h

/-- The integer points are injective: only `0` maps to the origin. -/
example : intPt (fun _ : Fin 3 => (1 : ℤ)) ≠ 0 := by
  rw [Ne, intPt_eq_zero_iff]
  intro h
  have := congrFun h 0
  simp at this

/-- Consumer of Theorem 3.1 in count form, with its exact binders. -/
example {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    (A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) (x : κ → EuclideanSpace ℝ ι) {r : ℝ}
    (f : 𝓢(EuclideanSpace ℝ ι, ℂ))
    (hdist : ∀ j k (n : ι → ℤ), x j - x k + A (intPt n) = 0 → j = k)
    (hsep : ∀ j k (n : ι → ℤ), x j - x k + A (intPt n) ≠ 0 →
      r ≤ ‖x j - x k + A (intPt n)‖)
    (hf : ∀ y, r ≤ ‖y‖ → (f y).re ≤ 0) (hFf : ∀ ξ, 0 ≤ (𝓕 (⇑f) ξ).re) :
    (Fintype.card κ : ℝ) * (𝓕 (⇑f) 0).re ≤ latticeDet A * (f 0).re :=
  cohnElkies_periodic_upperBound A x f hdist hsep hf hFf

/-- Boundary case: one offset on the integer lattice. The only separation constraint is
between distinct lattice points, which are at distance at least one. -/
example {ι : Type*} [Fintype ι] (f : 𝓢(EuclideanSpace ℝ ι, ℂ))
    (hsep : ∀ n : ι → ℤ, intPt n ≠ 0 → 1 ≤ ‖intPt n‖)
    (hf : ∀ y, 1 ≤ ‖y‖ → (f y).re ≤ 0) (hFf : ∀ ξ, 0 ≤ (𝓕 (⇑f) ξ).re) :
    (𝓕 (⇑f) 0).re ≤ (f 0).re := by
  have h := cohnElkies_periodic_upperBound (κ := Unit)
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ ι)) (fun _ => 0) f
    (fun _ _ _ _ => rfl) (fun _ _ n hn => by simpa using hsep n (by simpa using hn)) hf hFf
  have h1 := latticeDet_refl (ι := ι)
  simpa [h1] using h

open scoped Classical in
/-- Consumer of the periodic-packing bridge in `ℝ⁴`. -/
example {P : Packing} (hP : P.IsPeriodic) (hne : P.centers.Nonempty) :
    ∃ (b : Module.Basis (Fin 4) ℝ Space) (offsets : Finset Space),
      P.centers = ⋃ c ∈ offsets,
        (fun w : Space => c + w) '' (Submodule.span ℤ (Set.range b) : Set Space) ∧
      ∀ f : 𝓢(Space, ℂ), (∀ y, 2 * P.radius ≤ ‖y‖ → (f y).re ≤ 0) →
        (∀ ξ, 0 ≤ (𝓕 (⇑f) ξ).re) →
        ((offsets.image
            (QuotientAddGroup.mk (s := (Submodule.span ℤ (Set.range b)).toAddSubgroup))).card
          : ℝ) * (𝓕 (⇑f) 0).re ≤ latticeDet (basisEquiv b) * (f 0).re :=
  cohnElkies_bound_of_isPeriodic hP hne

/-- The density corollary takes the counting rung as an explicit hypothesis. -/
example (hD : PeriodicUpperDensityLe) {P : Packing} (hP : P.IsPeriodic)
    (hne : P.centers.Nonempty) (f : 𝓢(Space, ℂ))
    (hf : ∀ y, 2 * P.radius ≤ ‖y‖ → (f y).re ≤ 0) (hFf : ∀ ξ, 0 ≤ (𝓕 (⇑f) ξ).re)
    (hF0 : 0 < (𝓕 (⇑f) 0).re) :
    upperDensity P ≤ ENNReal.ofReal
      ((MeasureTheory.volume (Metric.ball (0 : Space) P.radius)).toReal * (f 0).re /
        (𝓕 (⇑f) 0).re) :=
  upperDensity_le_of_cohnElkies hD hP hne f hf hFf hF0

#print axioms intPt
#print axioms intPt_zero
#print axioms intPt_eq_zero_iff
#print axioms latticeDet
#print axioms dualMap
#print axioms det_ne_zero
#print axioms latticeDet_pos
#print axioms latticeDet_refl
#print axioms integral_comp_continuousLinearEquiv
#print axioms fourier_comp_continuousLinearEquiv
#print axioms summable_norm_schwartz_intPt
#print axioms summable_schwartz_add_intPt
#print axioms tsum_eq_tsum_fourier_lattice
#print axioms summable_schwartz_add_lattice
#print axioms summable_norm_fourier_dualLattice
#print axioms cohnElkies_periodic_upperBound
#print axioms cohnElkies_periodic_centerCount_le
#print axioms basisEquiv
#print axioms basisEquiv_intPt
#print axioms mem_span_iff_basisEquiv
#print axioms cohnElkies_periodicPacking_bound
#print axioms cohnElkies_bound_of_isPeriodic
#print axioms PeriodicUpperDensityLe
#print axioms upperDensity_le_of_cohnElkies

end

end MathlibExtTest.Analysis.Fourier.CohnElkiesLP
