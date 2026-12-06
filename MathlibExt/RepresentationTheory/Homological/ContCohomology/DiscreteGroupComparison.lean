/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.Homological.ContCohomology.DiscreteGroupCochains
public import MathlibExt.RepresentationTheory.Homological.ContCohomology.LongExactSequence
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic

/-!
# Continuous cohomology of a discrete group is group cohomology

Let `G` be a group with the discrete topology and `X` a topological representation of `G` over
a commutative ring `k` with a topology. Forgetting topologies, the complex of homogeneous cochains
`TopRep.homogeneousCochains X` is isomorphic to the complex of inhomogeneous cochains of the
underlying representation `X.toRep`, and so the continuous cohomology of `X` is the group
cohomology of `X.toRep`. This is the `TODO` "Show that it coincides with `groupCohomology` for
discrete groups" of `Mathlib.RepresentationTheory.Homological.ContCohomology.Basic`.

* `TopRep.homogeneousCochainsIso X`: the isomorphism of cochain complexes of `k`-modules, given in
  each degree by `TopRep.homogeneousCochainsLinearEquiv`.
* `ContinuousCohomology.discreteIso X n`: the isomorphism `Hⁿ_cts(G, X) ≅ Hⁿ(G, X)` of
  `k`-modules.
-/

public section

open CategoryTheory

namespace TopRep

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [DiscreteTopology G]

/-- For a group `G` with the discrete topology and a topological representation `X` of `G` over a
commutative ring `k` with a topology, the complex of homogeneous cochains of `X`, with the
topologies forgotten, is isomorphic to the complex of inhomogeneous cochains of the underlying
representation `X.toRep`. In degree `n` the isomorphism is
`TopRep.homogeneousCochainsLinearEquiv X n`. -/
noncomputable def homogeneousCochainsIso (X : TopRep.{u, u, u} k G) :
    ((forget₂ (TopModuleCat k) (ModuleCat k)).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (homogeneousCochains X) ≅
      groupCohomology.inhomogeneousCochains X.toRep :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (homogeneousCochainsLinearEquiv X n).toModuleIso) fun i j (h : i + 1 = j) => by
      subst h
      ext c : 2
      rw [groupCohomology.inhomogeneousCochains.d_def]
      exact (homogeneousCochainsLinearEquiv_d X i c).symm

-- The degree-`n` component of `homogeneousCochainsIso X` is
-- `homogeneousCochainsLinearEquiv X n`.
theorem homogeneousCochainsIso_hom_f (X : TopRep.{u, u, u} k G) (n : ℕ) :
    (homogeneousCochainsIso X).hom.f n = (homogeneousCochainsLinearEquiv X n).toModuleIso.hom := by
  unfold homogeneousCochainsIso
  rfl

end TopRep

namespace ContinuousCohomology

open TopRep

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [Group G]
  [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]

/-- **Continuous cohomology of a discrete group is group cohomology.** For a group `G` with the
discrete topology and a topological representation `X` of `G` over a commutative ring `k` with a
topology, the continuous cohomology `Hⁿ_cts(G, X)`, as a `k`-module, is isomorphic to the group
cohomology `Hⁿ(G, X)` of the underlying representation `X.toRep`. The isomorphism is induced by
`TopRep.homogeneousCochainsIso X`, as forgetting topologies preserves homology. This is the `TODO`
"Show that it coincides with `groupCohomology` for discrete groups" of Mathlib's
`Mathlib.RepresentationTheory.Homological.ContCohomology.Basic`. -/
noncomputable def discreteIso (X : TopRep.{u, u, u} k G) (n : ℕ) :
    (forget₂ (TopModuleCat k) (ModuleCat k)).obj (continuousCohomology n X) ≅
      groupCohomology X.toRep n :=
  toModuleCatHomologyIso X n ≪≫ HomologicalComplex.homologyMapIso (homogeneousCochainsIso X) n

-- `discreteIso X n` is `toModuleCatHomologyIso X n` followed by the map induced on homology by
-- `homogeneousCochainsIso X`.
theorem discreteIso_hom (X : TopRep.{u, u, u} k G) (n : ℕ) :
    (discreteIso X n).hom = (toModuleCatHomologyIso X n).hom ≫
      HomologicalComplex.homologyMap (homogeneousCochainsIso X).hom n := by
  unfold discreteIso
  rfl

end ContinuousCohomology

end
