/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import MathlibExt.Geometry.Manifold.Instances.QuotientManifold

import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Quotients of normed spaces by discrete lattices: complex tori in any dimension

Let `E` be a normed space over a nontrivially normed field `𝕜` and `Γ` a `ℤ`-submodule of `E` that
is discrete. When `E` is moreover locally compact, the quotient `E ⧸ Γ` is a manifold modelled on
`E`, with charts the local inverses of the quotient map, and the quotient map is an analytic local
diffeomorphism. When `E` is a
finite-dimensional complex vector space `V` and `Γ` a full lattice (`IsZLattice ℝ Γ`), this makes
the complex torus `V ⧸ Γ` a compact connected complex manifold of dimension `dim_ℂ V`, and `Γ`
has rank `2 dim_ℂ V`.

* `Submodule.Quotient.isAddQuotientCoveringMap_mk`, `Submodule.Quotient.isLocalHomeomorph_mk`:
  the quotient map `E → E ⧸ Γ` is a quotient covering map for the action of `Γ` by translations,
  in particular a local homeomorphism.
* `T3Space (E ⧸ Γ)`; `ConnectedSpace (E ⧸ Γ)` if `E` is connected; `CompactSpace (E ⧸ Γ)` for a
  `ℤ`-lattice `Γ` of a finite-dimensional real normed space.
* `ChartedSpace E (E ⧸ Γ)` (for locally compact `E`, e.g. finite-dimensional over `ℝ` or `ℂ`):
  Mathlib's charted space structure on the quotient by a free, properly
  discontinuous action (`AddAction.instChartedSpaceQuotient`); its charts are local inverses of the
  quotient map (`Submodule.Quotient.symm_apply_of_mem_atlas`,
  `Submodule.Quotient.mk_apply_of_mem_atlas`).
* `IsManifold 𝓘(𝕜, E) ω (E ⧸ Γ)`, `Submodule.Quotient.isLocalDiffeomorph_mk` and
  `Submodule.Quotient.contMDiff_mk`, from `AddSubgroup.isManifold_quotient_op` and
  `AddSubgroup.isLocalDiffeomorph_quotientMk_op`
  (`MathlibExt.Geometry.Manifold.Instances.QuotientManifold`).
* `ZLattice.rank_eq_two_mul_finrank_complex`: a `ℤ`-lattice in a finite-dimensional complex
  vector space `V` has rank `2 dim_ℂ V`.

The quotient topology of `E ⧸ Γ` agrees definitionally with the topology of the orbit space
`AddAction.orbitRel.Quotient Γ.toAddSubgroup.op E`, and the charted-space instance is Mathlib's
orbit-space instance.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer (2005),
  Section 2.1, Example 2.1.14(i) (complex tori `V ⧸ Γ`).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Function Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] (Γ : Submodule ℤ E) [DiscreteTopology Γ]

/-- A discrete `ℤ`-submodule is discrete as an additive subgroup. -/
instance discreteTopology_toAddSubgroup : DiscreteTopology Γ.toAddSubgroup :=
  inferInstanceAs (DiscreteTopology Γ)

/-- A discrete `ℤ`-submodule is a discrete subset. -/
theorem isDiscrete_coe : IsDiscrete (Γ : Set E) :=
  isDiscrete_iff_discreteTopology.2 ‹_›

end Submodule

namespace Submodule.Quotient

variable {E : Type*} [NormedAddCommGroup E] (Γ : Submodule ℤ E) [DiscreteTopology Γ]

/-- For a discrete `ℤ`-submodule `Γ` of a normed additive commutative group `E`, the quotient map
`E → E ⧸ Γ` is a quotient covering map for the action of `Γ` by translations. -/
theorem isAddQuotientCoveringMap_mk :
    IsAddQuotientCoveringMap (Submodule.Quotient.mk : E → E ⧸ Γ) Γ.toAddSubgroup.op :=
  AddSubgroup.isAddQuotientCoveringMap _ (isDiscrete_coe Γ)

/-- For a discrete `ℤ`-submodule `Γ` of a normed additive commutative group `E`, the quotient map
`E → E ⧸ Γ` is a local homeomorphism. -/
theorem isLocalHomeomorph_mk : IsLocalHomeomorph (Submodule.Quotient.mk : E → E ⧸ Γ) :=
  (isAddQuotientCoveringMap_mk Γ).isLocalHomeomorph

/-- The quotient `E ⧸ Γ` by a discrete `ℤ`-submodule is a regular Hausdorff space. -/
instance t3Space : T3Space (E ⧸ Γ) :=
  have : IsClosed (Γ.toAddSubgroup : Set E) := AddSubgroup.isClosed_of_discreteTopology
  inferInstanceAs (T3Space (E ⧸ Γ.toAddSubgroup))

omit [DiscreteTopology Γ] in
/-- The quotient `E ⧸ Γ` of a connected space by any `ℤ`-submodule is connected: Mathlib's
`Quotient.instConnectedSpace`. -/
instance connectedSpace [ConnectedSpace E] : ConnectedSpace (E ⧸ Γ) :=
  inferInstanceAs (ConnectedSpace (_root_.Quotient Γ.quotientRel))

/-- The quotient of a finite-dimensional real normed space by a `ℤ`-lattice is compact. -/
instance compactSpace [NormedSpace ℝ E] [FiniteDimensional ℝ E] [IsZLattice ℝ Γ] :
    CompactSpace (E ⧸ Γ) := by
  refine isCompact_univ_iff.1 ?_
  rw [← (Submodule.Quotient.mk_surjective Γ).range_eq]
  refine IsZLattice.isCompact_range_of_periodic Γ _ continuous_quotient_mk' fun z w hw => ?_
  exact (Submodule.Quotient.eq _).2 (by simpa using hw)

variable [LocallyCompactSpace E]

/-- For a discrete `ℤ`-submodule `Γ` of a locally compact normed additive commutative group `E`, the
charted space structure on `E ⧸ Γ` given by Mathlib's charted space structure on the quotient of `E`
by the free, properly discontinuous action of `Γ` by translations
(`AddAction.instChartedSpaceQuotient`). Its charts are local inverses of the quotient map. -/
instance chartedSpace : ChartedSpace E (E ⧸ Γ) :=
  inferInstanceAs (ChartedSpace E (AddAction.orbitRel.Quotient Γ.toAddSubgroup.op E))

/-- For a discrete `ℤ`-submodule `Γ` of a locally compact normed additive commutative group `E`,
with the quotient atlas constructed here (`Submodule.Quotient.chartedSpace`), the inverse of every
chart `e` of the atlas is the quotient map. -/
theorem symm_apply_of_mem_atlas {e : OpenPartialHomeomorph (E ⧸ Γ) E}
    (he : e ∈ atlas E (E ⧸ Γ)) (z : E) : e.symm z = Submodule.Quotient.mk z := by
  have key (a : E)
      (hf : IsLocalHomeomorph (_root_.Quotient.mk (AddAction.orbitRel Γ.toAddSubgroup.op E))) :
      ((hf.localInverseAt a).trans (chartAt E a)).symm z =
        _root_.Quotient.mk (AddAction.orbitRel Γ.toAddSubgroup.op E) z := by
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.coe_trans,
      comp_apply, IsLocalHomeomorph.localInverseAt_symm, chartAt_self_eq]
    rfl
  obtain ⟨q, rfl⟩ := he
  exact key _ _

/-- For a discrete `ℤ`-submodule `Γ` of a locally compact normed additive commutative group `E`,
with the quotient atlas constructed here (`Submodule.Quotient.chartedSpace`), every chart `e` of the
atlas sends each point of its source to a representative of that point. -/
theorem mk_apply_of_mem_atlas {e : OpenPartialHomeomorph (E ⧸ Γ) E}
    (he : e ∈ atlas E (E ⧸ Γ)) {q : E ⧸ Γ} (hq : q ∈ e.source) :
    (Submodule.Quotient.mk (e q) : E ⧸ Γ) = q := by
  rw [← symm_apply_of_mem_atlas Γ he]
  exact e.left_inv hq

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]

/-- For a discrete `ℤ`-submodule `Γ` of a locally compact normed space `E` over a nontrivially
normed field `𝕜`, the quotient `E ⧸ Γ`, with the quotient atlas constructed here, is an analytic
manifold modelled on `E`. -/
instance isManifold : IsManifold 𝓘(𝕜, E) ω (E ⧸ Γ) :=
  AddSubgroup.isManifold_quotient_op Γ.toAddSubgroup

/-- For a discrete `ℤ`-submodule `Γ` of a locally compact normed space `E` over a nontrivially
normed field `𝕜`, the quotient map `E → E ⧸ Γ` is an analytic local diffeomorphism for the analytic
structure of `Submodule.Quotient.isManifold`. -/
theorem isLocalDiffeomorph_mk :
    IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) ω (Submodule.Quotient.mk : E → E ⧸ Γ) :=
  AddSubgroup.isLocalDiffeomorph_quotientMk_op Γ.toAddSubgroup

/-- For a discrete `ℤ`-submodule `Γ` of a locally compact normed space `E` over a nontrivially
normed field `𝕜`, the quotient map `E → E ⧸ Γ` is analytic for the analytic structure of
`Submodule.Quotient.isManifold`. -/
theorem contMDiff_mk : ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, E) ω (Submodule.Quotient.mk : E → E ⧸ Γ) :=
  (isLocalDiffeomorph_mk (𝕜 := 𝕜) Γ).contMDiff

end Submodule.Quotient

/-- A `ℤ`-lattice `Γ` in a finite-dimensional complex normed space `V` (discrete, and spanning `V`
over `ℝ`) has rank `2 dim_ℂ V`. -/
theorem ZLattice.rank_eq_two_mul_finrank_complex {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] (Γ : Submodule ℤ V) [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] : Module.finrank ℤ Γ = 2 * Module.finrank ℂ V := by
  rw [ZLattice.rank ℝ Γ, finrank_real_of_complex]
