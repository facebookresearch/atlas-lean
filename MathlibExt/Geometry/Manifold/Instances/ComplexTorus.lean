/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import MathlibExt.Geometry.Manifold.Instances.LatticeQuotient

/-!
# Complex tori as compact complex manifolds

Let `L : PeriodPair` be a pair of `ℝ`-linearly independent complex numbers and `L.lattice` the
lattice they span. This file makes the complex torus `ℂ ⧸ L.lattice` a compact, connected,
one-dimensional complex manifold, with the quotient map an analytic local diffeomorphism. The
instances are those of `MathlibExt.Geometry.Manifold.Instances.LatticeQuotient` for the quotient of
a normed space by a discrete `ℤ`-submodule, applied to the `ℤ`-submodule `L.lattice` (not to the
underlying additive subgroup); this file adds the results specific to period lattices.

* `IsDiscrete.eventually_eq_of_continuousOn_mem`: a continuous function on an open set with values
  in a discrete set is locally constant; in particular
  (`PeriodPair.eventually_eq_of_continuousOn_mem_lattice`) for functions with values in
  `L.lattice`. Consequently, a continuous function `ρ` on an
  open set with `ρ z ≡ z` modulo `L.lattice` is locally a translation, and is analytic
  (`PeriodPair.eventually_eq_add_of_mk_eq`, `PeriodPair.contDiffOn_of_mk_eq`).
* `PeriodPair.isAddQuotientCoveringMap_mk`: the quotient map `ℂ → ℂ ⧸ L.lattice` is a quotient
  covering map for the action of `L.lattice` by translations.
* `CompactSpace (ℂ ⧸ L.lattice)`, `ConnectedSpace (ℂ ⧸ L.lattice)`, `T3Space (ℂ ⧸ L.lattice)`,
  `ChartedSpace ℂ (ℂ ⧸ L.lattice)` and `IsManifold 𝓘(ℂ) ω (ℂ ⧸ L.lattice)`: instances from
  `MathlibExt.Geometry.Manifold.Instances.LatticeQuotient`; the charts are local inverses of the
  quotient map (`PeriodPair.symm_apply_of_mem_atlas`, `PeriodPair.mk_apply_of_mem_atlas`).
* `PeriodPair.isLocalDiffeomorph_mk`: the quotient map is an analytic local diffeomorphism.
* `PeriodPair.contMDiffOn_localInverseAt`: the local inverses of the quotient map are analytic.

The type `ℂ ⧸ L.lattice` is the quotient by the `ℤ`-submodule `L.lattice`, as used with the
Weierstrass `℘` function. Its topology is the quotient topology, which is definitionally the one
on Mathlib's quotient `AddAction.orbitRel.Quotient L.lattice.toAddSubgroup.op ℂ`, so the
results on that quotient apply directly.

## References

* R. Miranda, *Algebraic Curves and Riemann Surfaces*, Graduate Studies in Mathematics 5,
  American Mathematical Society, 1995, Chapter I, Section 2 (complex tori as compact Riemann
  surfaces).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

/-- A continuous function on an open set `U` with values in a discrete set `s` is locally constant
on `U`. -/
theorem IsDiscrete.eventually_eq_of_continuousOn_mem {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {s : Set Y} (hs : IsDiscrete s) {f : X → Y} {U : Set X} (hU : IsOpen U)
    (hf : ContinuousOn f U) (hfs : ∀ z ∈ U, f z ∈ s) {z₀ : X} (hz₀ : z₀ ∈ U) :
    ∀ᶠ z in 𝓝 z₀, f z = f z₀ := by
  obtain ⟨V, hV, hVs⟩ := isDiscrete_iff_forall_mem_exists_isOpen.1 hs (f z₀) (hfs z₀ hz₀)
  have hcont : ContinuousAt f z₀ := hf.continuousAt (hU.mem_nhds hz₀)
  have hfz₀ : f z₀ ∈ V := (hVs.symm.subset rfl).1
  filter_upwards [hcont.preimage_mem_nhds (hV.mem_nhds hfz₀), hU.mem_nhds hz₀] with z hzV hzU
  have : f z ∈ V ∩ s := ⟨hzV, hfs z hzU⟩
  rwa [hVs] at this

namespace PeriodPair

variable (L : PeriodPair)

/-! ### Lattice-valued functions and translations -/

/-- The lattice of a period pair is a discrete subset of `ℂ`. -/
theorem isDiscrete_lattice : IsDiscrete (L.lattice : Set ℂ) :=
  isDiscrete_iff_discreteTopology.2 (inferInstanceAs (DiscreteTopology L.lattice))

/-- A continuous function on an open set `U` of `ℂ` with values in the lattice `L.lattice` is
locally constant on `U`. -/
theorem eventually_eq_of_continuousOn_mem_lattice {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : ContinuousOn f U) (hfL : ∀ z ∈ U, f z ∈ L.lattice) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    ∀ᶠ z in 𝓝 z₀, f z = f z₀ :=
  L.isDiscrete_lattice.eventually_eq_of_continuousOn_mem hU hf hfL hz₀

/-- Let `ρ` be a continuous function on an open set `U` of `ℂ` with `ρ z - z ∈ L.lattice` for
`z ∈ U`. Near each point `z₀` of `U`, `ρ` is the translation by `ρ z₀ - z₀`. -/
theorem eventually_eq_add_of_mk_eq {ρ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hρ : ContinuousOn ρ U)
    (h : ∀ z ∈ U, (Submodule.Quotient.mk (ρ z) : ℂ ⧸ L.lattice) = Submodule.Quotient.mk z)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    ∀ᶠ z in 𝓝 z₀, ρ z = z + (ρ z₀ - z₀) := by
  have hL : ∀ z ∈ U, ρ z - z ∈ L.lattice := fun z hz ↦ (Submodule.Quotient.eq _).1 (h z hz)
  filter_upwards [L.eventually_eq_of_continuousOn_mem_lattice hU (hρ.sub continuousOn_id) hL
    hz₀] with z hz
  have : ρ z - z = ρ z₀ - z₀ := by simpa using hz
  linear_combination this

/-- Let `ρ` be a continuous function on an open set `U` of `ℂ` with `ρ z - z ∈ L.lattice` for
`z ∈ U`. Then `ρ` is analytic on `U`. -/
theorem contDiffOn_of_mk_eq {ρ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hρ : ContinuousOn ρ U)
    (h : ∀ z ∈ U, (Submodule.Quotient.mk (ρ z) : ℂ ⧸ L.lattice) = Submodule.Quotient.mk z) :
    ContDiffOn ℂ ω ρ U := fun _ hz₀ ↦
  ((contDiff_id.add contDiff_const).contDiffAt.congr_of_eventuallyEq
    (L.eventually_eq_add_of_mk_eq hU hρ h hz₀)).contDiffWithinAt

/-! ### The quotient map and the complex manifold structure -/

/-- The quotient map `ℂ → ℂ ⧸ L.lattice` is a quotient covering map for the action of `L.lattice`
by translations. -/
theorem isAddQuotientCoveringMap_mk :
    IsAddQuotientCoveringMap (Submodule.Quotient.mk : ℂ → ℂ ⧸ L.lattice)
      L.lattice.toAddSubgroup.op :=
  Submodule.Quotient.isAddQuotientCoveringMap_mk L.lattice

/-- The quotient map `ℂ → ℂ ⧸ L.lattice` is a local homeomorphism. -/
theorem isLocalHomeomorph_mk : IsLocalHomeomorph (Submodule.Quotient.mk : ℂ → ℂ ⧸ L.lattice) :=
  Submodule.Quotient.isLocalHomeomorph_mk L.lattice

/-- The inverse of a chart of the complex torus is the quotient map. -/
theorem symm_apply_of_mem_atlas {e : OpenPartialHomeomorph (ℂ ⧸ L.lattice) ℂ}
    (he : e ∈ atlas ℂ (ℂ ⧸ L.lattice)) (z : ℂ) : e.symm z = Submodule.Quotient.mk z :=
  Submodule.Quotient.symm_apply_of_mem_atlas L.lattice he z

/-- A chart of the complex torus sends each point of its source to a representative of that
point. -/
theorem mk_apply_of_mem_atlas {e : OpenPartialHomeomorph (ℂ ⧸ L.lattice) ℂ}
    (he : e ∈ atlas ℂ (ℂ ⧸ L.lattice)) {q : ℂ ⧸ L.lattice} (hq : q ∈ e.source) :
    (Submodule.Quotient.mk (e q) : ℂ ⧸ L.lattice) = q :=
  Submodule.Quotient.mk_apply_of_mem_atlas L.lattice he hq

/-- The quotient map `ℂ → ℂ ⧸ L.lattice` is an analytic local diffeomorphism. -/
theorem isLocalDiffeomorph_mk :
    IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω (Submodule.Quotient.mk : ℂ → ℂ ⧸ L.lattice) :=
  Submodule.Quotient.isLocalDiffeomorph_mk L.lattice

/-- The quotient map `ℂ → ℂ ⧸ L.lattice` is analytic. -/
theorem contMDiff_mk : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (Submodule.Quotient.mk : ℂ → ℂ ⧸ L.lattice) :=
  Submodule.Quotient.contMDiff_mk L.lattice

/-- The local inverse `localInverseAt x` of the quotient map at `x` is analytic on its source. -/
theorem contMDiffOn_localInverseAt (x : ℂ) :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (L.isLocalHomeomorph_mk.localInverseAt x)
      (L.isLocalHomeomorph_mk.localInverseAt x).source := by
  set f := L.isLocalHomeomorph_mk.localInverseAt x
  rw [contMDiffOn_iff]
  refine ⟨f.continuousOn, fun q z ↦ ?_⟩
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_source, preimage_univ, inter_univ,
    PartialEquiv.refl_coe, id_comp, extChartAt_coe_symm, modelWithCornersSelf_coe_symm, comp_id,
    extChartAt_target, modelWithCornersSelf_coe, range_id, preimage_id_eq]
  have he := chart_mem_atlas ℂ q
  refine L.contDiffOn_of_mk_eq ((chartAt ℂ q).isOpen_inter_preimage_symm f.open_source)
    (f.continuousOn.comp ((chartAt ℂ q).continuousOn_symm.mono fun w hw ↦ hw.1) fun w hw ↦ hw.2)
    fun w hw ↦ ?_
  rw [comp_apply, L.isLocalHomeomorph_mk.apply_localInverseAt_of_mem hw.2,
    L.symm_apply_of_mem_atlas he]

end PeriodPair
