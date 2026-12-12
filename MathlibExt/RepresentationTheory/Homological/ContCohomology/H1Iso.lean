/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.Homological.ContCohomology.H1Cocycles
public import Mathlib.Algebra.Category.ModuleCat.Topology.Homology
import Mathlib.Tactic

/-!
# Degree-one continuous cohomology as cocycles modulo coboundaries

Let `X` be a topological representation of a topological group `G` on which `G` acts jointly
continuously. Then Mathlib's `continuousCohomology 1 X` is `k`-linearly isomorphic to the continuous
inhomogeneous `1`-cocycles `ContinuousCohomology.oneCocycles X` modulo the coboundaries
`ContinuousCohomology.oneCoboundaries X` (`ContinuousCohomology.h1Equiv`), and the class of a
homogeneous `1`-cocycle `σ` goes to the class of `g ↦ σ 1 g`
(`ContinuousCohomology.h1Equiv_π_apply`).

The homology of the short complex of homogeneous cochains in degrees `0 → 1 → 2` is computed with
the explicit left homology data of `TopModuleCat` (kernel of the second map, quotient by the image
of the first), and the degree-one cocycles and coboundaries are identified through
`ContinuousCohomology.oneCocyclesEquiv` and
`ContinuousCohomology.oneCocyclesMap_mem_oneCoboundaries_iff`.

## Main results

* `ContinuousCohomology.h1Equiv`
* `ContinuousCohomology.h1Equiv_π_apply`
-/

@[expose] public section

namespace ContinuousCohomology

open CategoryTheory Limits TopRep ContRepresentation

variable {k G : Type*} [Ring k] [Group G] [TopologicalSpace k] [TopologicalSpace G]
  [IsTopologicalGroup G]
variable (X : TopRep k G)

/-- The map from homogeneous `0`-cochains to the kernel of the differential on homogeneous
`1`-cochains, induced by the differential. -/
noncomputable abbrev h1F :
    (homogeneousCochains X).X 0 ⟶ TopModuleCat.ker ((homogeneousCochains X).d 1 2) :=
  (TopModuleCat.isLimitKer ((homogeneousCochains X).d 1 2)).lift
    (KernelFork.ofι ((homogeneousCochains X).d 0 1) ((homogeneousCochains X).d_comp_d 0 1 2))

/-- The explicit left homology data of the short complex of homogeneous cochains in degrees
`0 → 1 → 2`: the kernel of the second map with the subspace topology, modulo the image of the
first map with the quotient topology. -/
noncomputable abbrev h1LeftHomologyData :
    ((homogeneousCochains X).sc' 0 1 2).LeftHomologyData where
  K := TopModuleCat.ker ((homogeneousCochains X).d 1 2)
  H := TopModuleCat.coker (h1F X)
  i := TopModuleCat.kerι _
  π := TopModuleCat.cokerπ (h1F X)
  wi := TopModuleCat.kerι_comp _
  hi := TopModuleCat.isLimitKer _
  wπ := TopModuleCat.comp_cokerπ _
  hπ := TopModuleCat.isColimitCoker _

/-- `continuousCohomology 1 X` is isomorphic to the homology of the explicit left homology
data `h1LeftHomologyData X`. -/
noncomputable def h1Iso : continuousCohomology 1 X ≅ TopModuleCat.coker (h1F X) :=
  (homogeneousCochains X).homologyIsoSc' 0 1 2 (by simp) (by simp) ≪≫
    (h1LeftHomologyData X).homologyIso

-- The map from homogeneous `0`-cochains to the kernel, pointwise.
lemma h1F_coe (τ : (homogeneousCochains X).X 0) :
    (((h1F X).hom τ : ((homogeneousCochains X).d 1 2).hom.ker) :
      (homogeneousCochains X).X 1) = ((homogeneousCochains X).d 0 1).hom τ := rfl

lemma mem_range_h1F_iff (σ : ((homogeneousCochains X).d 1 2).hom.ker) :
    σ ∈ LinearMap.range ((h1F X).hom :
      (homogeneousCochains X).X 0 →ₗ[k] ((homogeneousCochains X).d 1 2).hom.ker) ↔
      σ.1 ∈ ((homogeneousCochains X).d 0 1).hom.range := by
  constructor
  · rintro ⟨τ, hτ⟩
    exact ⟨τ, by rw [← hτ]; rfl⟩
  · rintro ⟨τ, hτ⟩
    exact ⟨τ, Subtype.ext (by rw [← hτ]; rfl)⟩

-- A homogeneous `1`-cocycle in the sense of homology, as an element of the kernel.
lemma iCycles_mem_ker (z : cocycles X 1) :
    ((homogeneousCochains X).iCycles 1).hom z ∈ ((homogeneousCochains X).d 1 2).hom.ker := by
  have := congrArg (fun φ => φ.hom z) ((homogeneousCochains X).iCycles_d 1 2)
  simpa [TopModuleCat.hom_comp] using this

variable {X} (h : Continuous fun p : G × X ↦ X.ρ p.1 p.2)
include h

lemma map_range_h1F :
    (LinearMap.range ((h1F X).hom :
      (homogeneousCochains X).X 0 →ₗ[k] ((homogeneousCochains X).d 1 2).hom.ker)).map
        (oneCocyclesEquiv h : ((homogeneousCochains X).d 1 2).hom.ker →ₗ[k] oneCocycles X) =
      (oneCoboundaries X).comap (oneCocycles X).subtype := by
  ext c
  rw [Submodule.mem_map_equiv, Submodule.mem_comap, Submodule.subtype_apply,
    mem_range_h1F_iff, ← oneCocyclesMap_mem_oneCoboundaries_iff,
    ← oneCocyclesEquiv_apply h, LinearEquiv.apply_symm_apply]

/-- **Degree-one continuous cohomology.** If the action of `G` on `X` is jointly continuous, then
`continuousCohomology 1 X` is `k`-linearly isomorphic to the continuous inhomogeneous
`1`-cocycles `oneCocycles X` modulo the coboundaries `oneCoboundaries X`; the class of a
homogeneous `1`-cocycle `σ` goes to the class of `g ↦ σ 1 g` (`h1Equiv_π_apply`). -/
noncomputable def h1Equiv :
    continuousCohomology 1 X ≃ₗ[k]
      oneCocycles X ⧸ (oneCoboundaries X).comap (oneCocycles X).subtype :=
  (h1Iso X).toContinuousLinearEquiv.toLinearEquiv.trans
    (Submodule.Quotient.equiv _ _ (oneCocyclesEquiv h) (map_range_h1F h))

/-- **The class of a cocycle.** `h1Equiv` sends the class of a homogeneous `1`-cocycle `z` to
the class of its inhomogeneous form `g ↦ z 1 g`. -/
theorem h1Equiv_π_apply (z : cocycles X 1) :
    h1Equiv h ((π X 1).hom z) =
      Submodule.Quotient.mk
        (oneCocyclesEquiv h ⟨((homogeneousCochains X).iCycles 1).hom z, iCycles_mem_ker X z⟩) := by
  set D := h1LeftHomologyData X
  -- the class of `z` in `D.H`
  have h1 : (h1Iso X).hom.hom ((π X 1).hom z) =
      D.π.hom (D.cyclesIso.hom.hom
        (((homogeneousCochains X).cyclesIsoSc' 0 1 2 (by simp) (by simp)).hom.hom z)) := by
    have e1 := congrArg (fun φ => φ.hom z)
      ((homogeneousCochains X).π_homologyIsoSc'_hom 0 1 2 (by simp) (by simp))
    have e2 := congrArg (fun φ => φ.hom
        (((homogeneousCochains X).cyclesIsoSc' 0 1 2 (by simp) (by simp)).hom.hom z))
      (D.homologyπ_comp_homologyIso_hom)
    simp only [TopModuleCat.hom_comp, ContinuousLinearMap.coe_comp, Function.comp_apply] at e1 e2
    simp only [h1Iso, Iso.trans_hom, TopModuleCat.hom_comp, ContinuousLinearMap.coe_comp,
      Function.comp_apply]
    rw [e1, e2]
  -- the element of the kernel
  have h2 : D.cyclesIso.hom.hom
      (((homogeneousCochains X).cyclesIsoSc' 0 1 2 (by simp) (by simp)).hom.hom z) =
      ⟨((homogeneousCochains X).iCycles 1).hom z, iCycles_mem_ker X z⟩ := by
    apply Subtype.ext
    have e3 := congrArg (fun φ => φ.hom
        (((homogeneousCochains X).cyclesIsoSc' 0 1 2 (by simp) (by simp)).hom.hom z))
      D.cyclesIso_hom_comp_i
    have e4 := congrArg (fun φ => φ.hom z)
      ((homogeneousCochains X).cyclesIsoSc'_hom_iCycles 0 1 2 (by simp) (by simp))
    simp only [TopModuleCat.hom_comp, ContinuousLinearMap.coe_comp, Function.comp_apply] at e3 e4
    change _ = ((homogeneousCochains X).iCycles 1).hom z
    rw [← e4, ← e3]
    rfl
  change (Submodule.Quotient.equiv _ _ (oneCocyclesEquiv h) (map_range_h1F h))
    ((h1Iso X).hom.hom ((π X 1).hom z)) = _
  rw [h1, h2]
  rfl

end ContinuousCohomology
