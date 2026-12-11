/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.Homological.ContCohomology.DiscreteGroupComparison

open CategoryTheory TopRep

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [Group G]
  [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]

#check @TopRep.homogeneousCochainsIso
#check @ContinuousCohomology.discreteIso

/-- The degree-`n` component of `homogeneousCochainsIso X` is
`homogeneousCochainsLinearEquiv X n`. -/
example (X : TopRep.{u, u, u} k G) (n : ℕ) :
    (homogeneousCochainsIso X).hom.f n = (homogeneousCochainsLinearEquiv X n).toModuleIso.hom :=
  homogeneousCochainsIso_hom_f X n

/-- In degree `1`, the component of `homogeneousCochainsIso X` sends a cochain `c` to
`g ↦ c (1, g₀)`. -/
example (X : TopRep.{u, u, u} k G) (c : (homogeneousCochains X).X 1) (g : Fin 1 → G) :
    ((homogeneousCochainsIso X).hom.f 1).hom c g = c.1 1 (g 0) := by
  rw [homogeneousCochainsIso_hom_f]
  exact homogeneousCochainsLinearEquiv_one_apply X c g

/-- `discreteIso X n` is `toModuleCatHomologyIso X n` followed by the map on homology induced by
`homogeneousCochainsIso X`. -/
example (X : TopRep.{u, u, u} k G) (n : ℕ) :
    (ContinuousCohomology.discreteIso X n).hom =
      (ContinuousCohomology.toModuleCatHomologyIso X n).hom ≫
        HomologicalComplex.homologyMap (homogeneousCochainsIso X).hom n :=
  ContinuousCohomology.discreteIso_hom X n

/-- The continuous cohomology of a discrete group in degree `n`, as group cohomology. -/
noncomputable example (X : TopRep.{u, u, u} k G) (n : ℕ) :
    (forget₂ (TopModuleCat k) (ModuleCat k)).obj (continuousCohomology n X) ≅
      groupCohomology X.toRep n :=
  ContinuousCohomology.discreteIso X n
