/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Topology.Homotopy.Lifting

import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import MathlibExt.Topology.Covering.Lemmas

/-!
# Smooth covering maps

This file studies maps between `C^n` manifolds that are local diffeomorphisms, in particular
covering maps that are local diffeomorphisms (smooth covering maps).

* **Lifting.** If `π : X → M` is a `C^n` local diffeomorphism, a continuous map `f` into `X` is
  `C^n` exactly when `π ∘ f` is (`IsLocalDiffeomorph.contMDiffAt_of_comp`,
  `IsLocalDiffeomorph.contMDiff_iff_comp`). In particular every continuous local section of `π` is
  `C^n` (`IsLocalDiffeomorph.contMDiffOn_of_section`), and a homeomorphism `h : X ≃ₜ X'` with
  `π' ∘ h = π`, for local diffeomorphisms `π`, `π'`, is a `C^n` diffeomorphism
  (`IsLocalDiffeomorph.diffeomorphOfHomeomorph`).
* **Smooth lifting through coverings.** If `π` is moreover a covering map, a `C^n` map `f` from a
  simply connected, locally path-connected charted space has a unique continuous lift through `π`
  with a prescribed value at one point, and this lift is `C^n`
  (`IsCoveringMap.exists_lift_contMDiff`).
* **Smooth structure on a covering space.** A local homeomorphism `π : X → M` into a charted space
  induces a charted space on `X`, whose chart at `x` is `π`, restricted to the target of
  `IsLocalHomeomorph.localInverseAt x`, followed by the chart of `M` at `π x`
  (`IsLocalHomeomorph.pullbackChartedSpace`). If `M` is a `C^n`
  manifold, so is `X`, and `π` is a `C^n` local diffeomorphism
  (`IsLocalHomeomorph.isManifold_pullbackChartedSpace`,
  `IsLocalHomeomorph.isLocalDiffeomorph_pullbackChartedSpace`). This structure is unique: if a
  charted space `X'` modelled on the same space admits a homeomorphism `h : X' ≃ₜ X` such that
  `π ∘ h` is a `C^n` local diffeomorphism, then `h` is a `C^n` diffeomorphism onto `X` with this
  structure (`IsLocalHomeomorph.exists_diffeomorph_pullbackChartedSpace`). For a covering map to a
  Hausdorff manifold, the total space is moreover Hausdorff
  (`IsCoveringMap.isManifold_t2Space_isLocalDiffeomorph`).

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Exercise 4.37 (local sections of smooth
  covering maps are smooth), and the smooth-structure clauses (existence and uniqueness) of
  Propositions 4.40 and 4.41, the boundary case being covered by working with a general model with
  corners. Second countability of the total space, and the boundary identity of Proposition 4.41,
  are not proved here.
* Adapted from Lean code by co-author Tsutomu Okano (toskua), his original work, which is not
  publicly available.
-/

@[expose] public section

open Set Filter Topology
open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E']
  [NormedSpace 𝕜 E'] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H H' G : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {I' : ModelWithCorners 𝕜 E' H'} {J : ModelWithCorners 𝕜 F G}
  {n : ℕ∞ω}

/-! ### Lifting through local diffeomorphisms -/

namespace IsLocalDiffeomorph

variable {X M P : Type*} [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace M]
  [ChartedSpace H' M] [TopologicalSpace P] [ChartedSpace G P] {π : X → M}

/-- Let `π : X → M` be a `C^n` local diffeomorphism and `f : P → X` a map that is continuous at
`p`. If `π ∘ f` is `C^n` at `p`, then `f` is `C^n` at `p`. -/
theorem contMDiffAt_of_comp (hπ : IsLocalDiffeomorph I I' n π) {f : P → X} {p : P}
    (hf : ContinuousAt f p) (hπf : ContMDiffAt J I' n (π ∘ f) p) : ContMDiffAt J I n f p := by
  have h := hπ (f p)
  refine (h.contMDiffAt_localInverse.comp_of_eq hπf rfl).congr_of_eventuallyEq ?_
  filter_upwards [hf.eventually h.localInverse_eventuallyEq_left] with q hq
  exact hq.symm

/-- Let `π : X → M` be a `C^n` local diffeomorphism and `f : P → X` a continuous map. Then `f` is
`C^n` if and only if `π ∘ f` is `C^n`. -/
theorem contMDiff_iff_comp (hπ : IsLocalDiffeomorph I I' n π) {f : P → X} (hf : Continuous f) :
    ContMDiff J I n f ↔ ContMDiff J I' n (π ∘ f) :=
  ⟨fun h => hπ.contMDiff.comp h, fun h p =>
    hπ.contMDiffAt_of_comp hf.continuousAt (h p)⟩

/-- Let `π : X → M` be a `C^n` local diffeomorphism, `U ⊆ M` an open set and `σ : M → X` a map that
is continuous on `U` with `π (σ y) = y` for `y ∈ U` (a continuous local section of `π` over `U`).
Then `σ` is `C^n` on `U`. -/
theorem contMDiffOn_of_section (hπ : IsLocalDiffeomorph I I' n π) {U : Set M} (hU : IsOpen U)
    {σ : M → X} (hσ : ContinuousOn σ U) (hπσ : ∀ y ∈ U, π (σ y) = y) :
    ContMDiffOn I' I n σ U := by
  intro y hy
  refine (hπ.contMDiffAt_of_comp (hσ.continuousAt (hU.mem_nhds hy)) ?_).contMDiffWithinAt
  refine contMDiffAt_id.congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hy] with z hz
  exact hπσ z hz

/-- Let `π : X → M` and `π' : X' → M` be `C^n` local diffeomorphisms and `h : X ≃ₜ X'` a
homeomorphism over `M`, that is, with `π' ∘ h = π`. Then `h` is a `C^n` diffeomorphism; this is
the `C^n` diffeomorphism `X ≃ X'` whose underlying map is `h`. -/
noncomputable def diffeomorphOfHomeomorph {X' : Type*} [TopologicalSpace X'] [ChartedSpace H X']
    {π' : X' → M} (hπ : IsLocalDiffeomorph I I' n π) (hπ' : IsLocalDiffeomorph I I' n π')
    (h : X ≃ₜ X') (hh : π' ∘ h = π) : X ≃ₘ^n⟮I, I⟯ X' where
  toEquiv := h.toEquiv
  contMDiff_toFun := (hπ'.contMDiff_iff_comp h.continuous).2 (hh ▸ hπ.contMDiff)
  contMDiff_invFun := by
    have hh' : π ∘ h.symm = π' := by
      rw [← hh]; funext x; simp
    exact (hπ.contMDiff_iff_comp h.symm.continuous).2 (hh' ▸ hπ'.contMDiff)

@[simp]
theorem coe_diffeomorphOfHomeomorph {X' : Type*} [TopologicalSpace X'] [ChartedSpace H X']
    {π' : X' → M} (hπ : IsLocalDiffeomorph I I' n π) (hπ' : IsLocalDiffeomorph I I' n π')
    (h : X ≃ₜ X') (hh : π' ∘ h = π) : ⇑(diffeomorphOfHomeomorph hπ hπ' h hh) = h :=
  rfl

end IsLocalDiffeomorph

namespace IsCoveringMap

variable {X M P : Type*} [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace M]
  [ChartedSpace H' M] [TopologicalSpace P] [ChartedSpace G P] {π : X → M}

/-- **Smooth lifting through smooth coverings.** Let `π : X → M` be a covering map that is a `C^n`
local diffeomorphism, and let `P` be a simply connected, locally path-connected charted space. Let
`f : P → M` be `C^n`, `p₀ ∈ P` and `x₀ ∈ X` with `π x₀ = f p₀`. Then there is a continuous
`f' : P → X` with `f' p₀ = x₀` and `π ∘ f' = f`; it is `C^n`, and every continuous `g : P → X`
with `g p₀ = x₀` and `π ∘ g = f` equals `f'`. -/
theorem exists_lift_contMDiff [SimplyConnectedSpace P] [LocallyPathConnectedSpace P]
    (hcov : IsCoveringMap π) (hπ : IsLocalDiffeomorph I I' n π) {f : P → M}
    (hf : ContMDiff J I' n f) (p₀ : P) (x₀ : X) (hx₀ : π x₀ = f p₀) :
    ∃ f' : C(P, X), (f' p₀ = x₀ ∧ π ∘ f' = f ∧ ContMDiff J I n f') ∧
      ∀ g : C(P, X), g p₀ = x₀ → π ∘ g = f → g = f' := by
  obtain ⟨f', ⟨h0, hcomp⟩, huniq⟩ :=
    hcov.existsUnique_continuousMap_lifts ⟨f, hf.continuous⟩ p₀ x₀ hx₀
  exact ⟨f', ⟨h0, hcomp, (hπ.contMDiff_iff_comp f'.continuous).2 (hcomp ▸ hf)⟩,
    fun g h1 h2 => huniq g ⟨h1, h2⟩⟩

end IsCoveringMap

/-! ### The pulled-back smooth structure -/

namespace IsLocalHomeomorph

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] [ChartedSpace H M] {π : X → M}

/-- Given a local homeomorphism `π : X → M` into a charted space `M` modelled on `H`, this is a
charted space structure on `X` modelled on `H`. For each `x : X`, let `V_x` be the target of the
local inverse `IsLocalHomeomorph.localInverseAt x`, an open neighbourhood of `x` on which `π` is
injective. The chart at `x` is the restriction of `π` to `V_x` followed by `chartAt H (π x)`, and
the atlas consists of these charts for all `x`. -/
@[instance_reducible]
noncomputable def pullbackChartedSpace (hπ : IsLocalHomeomorph π) : ChartedSpace H X where
  atlas := {e | ∃ x, e = (hπ.localInverseAt x).symm ≫ₕ chartAt H (π x)}
  chartAt x := (hπ.localInverseAt x).symm ≫ₕ chartAt H (π x)
  mem_chart_source x := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    refine ⟨hπ.self_mem_localInverseAt_target, ?_⟩
    rw [mem_preimage, hπ.localInverseAt_symm]
    exact mem_chart_source H (π x)
  chart_mem_atlas x := ⟨x, rfl⟩

/-- For the charted space structure pulled back along a local homeomorphism `π : X → M`, the chart
at `x` is `π`, restricted to the target of `IsLocalHomeomorph.localInverseAt x`, followed by the
chart of `M` at `π x`. -/
theorem pullbackChartedSpace_chartAt (hπ : IsLocalHomeomorph π) (x : X) :
    @chartAt H _ X _ hπ.pullbackChartedSpace x =
      (hπ.localInverseAt x).symm ≫ₕ chartAt H (π x) :=
  rfl

/-- Let `π : X → M` be a local homeomorphism into a `C^n` manifold `M`. Then `X`, with the charted
space structure pulled back along `π`, is a `C^n` manifold. -/
theorem isManifold_pullbackChartedSpace [IsManifold I n M] (hπ : IsLocalHomeomorph π) :
    letI := hπ.pullbackChartedSpace (H := H)
    IsManifold I n X := by
  let _ := hπ.pullbackChartedSpace (H := H)
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
  set a := (hπ.localInverseAt x).symm
  set b := (hπ.localInverseAt y).symm
  set φ := chartAt H (π x)
  set ψ := chartAt H (π y)
  have ha : ⇑a = π := hπ.localInverseAt_symm x
  have hb : ⇑b = π := hπ.localInverseAt_symm y
  have hbase : ContDiffOn 𝕜 n (I ∘ (φ.symm ≫ₕ ψ) ∘ I.symm)
      (I.symm ⁻¹' (φ.symm ≫ₕ ψ).source ∩ range I) :=
    ((contDiffGroupoid n I).compatible (chart_mem_atlas H (π x))
      (chart_mem_atlas H (π y))).1
  -- on its domain, a change of chart of `X` equals the change of chart of `M` below it
  have key : ∀ w ∈ ((a ≫ₕ φ).symm ≫ₕ (b ≫ₕ ψ)).source,
      ((a ≫ₕ φ).symm ≫ₕ (b ≫ₕ ψ)) w = (φ.symm ≫ₕ ψ) w ∧ w ∈ (φ.symm ≫ₕ ψ).source := by
    intro w hw
    simp only [OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_source,
      mem_inter_iff, mem_preimage, OpenPartialHomeomorph.coe_trans, Function.comp_apply] at hw
    obtain ⟨⟨hwφ, hwa⟩, -, hwψ⟩ := hw
    have hba : b (a.symm (φ.symm w)) = φ.symm w := by
      rw [hb, ← ha]; exact a.right_inv hwa
    rw [hba] at hwψ
    refine ⟨?_, ?_⟩
    · simp only [OpenPartialHomeomorph.coe_trans,
        OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, Function.comp_apply, hba]
    · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
      exact ⟨hwφ, hwψ⟩
  refine hbase.congr_mono (fun w hw => ?_) (fun w hw => ⟨(key _ hw.1).2, hw.2⟩)
  simp only [Function.comp_apply, (key _ hw.1).1]

/-- Let `π : X → M` be a local homeomorphism into a `C^n` manifold `M`. Then `π` is a `C^n` local
diffeomorphism for the charted space structure on `X` pulled back along `π`. -/
theorem isLocalDiffeomorph_pullbackChartedSpace [IsManifold I n M] (hπ : IsLocalHomeomorph π) :
    letI := hπ.pullbackChartedSpace (H := H)
    IsLocalDiffeomorph I I n π := by
  let _ := hπ.pullbackChartedSpace (H := H)
  have : IsManifold I n X := hπ.isManifold_pullbackChartedSpace
  -- smoothness of `π`: locally `π = φ⁻¹ ∘ (chart of X)` for a chart `φ` of `M`
  have hsmooth : ContMDiff I I n π := by
    intro z
    set c := chartAt H z
    have hc : c = (hπ.localInverseAt z).symm ≫ₕ chartAt H (π z) := rfl
    have hz : z ∈ c.source := mem_chart_source H z
    have h1 : ContMDiffAt I I n c z := (contMDiffOn_chart z hz).contMDiffAt
      (c.open_source.mem_nhds hz)
    have hcz : c z ∈ (chartAt H (π z)).target := by
      rw [hc, OpenPartialHomeomorph.coe_trans, Function.comp_apply]
      exact (chartAt H (π z)).map_source (by
        rw [hπ.localInverseAt_symm]; exact mem_chart_source H (π z))
    have h2 : ContMDiffAt I I n (chartAt H (π z)).symm (c z) :=
      (contMDiffOn_chart_symm (c z) hcz).contMDiffAt
        ((chartAt H (π z)).open_target.mem_nhds hcz)
    refine (h2.comp z h1).congr_of_eventuallyEq ?_
    filter_upwards [c.open_source.mem_nhds hz] with w hw
    rw [hc, OpenPartialHomeomorph.trans_source] at hw
    simp only [Function.comp_apply, hc, OpenPartialHomeomorph.coe_trans]
    rw [hπ.localInverseAt_symm] at hw ⊢
    exact ((chartAt H (π z)).left_inv hw.2).symm
  intro x
  set e := hπ.localInverseAt x
  -- smoothness of the local inverse: locally it is `c⁻¹ ∘ φ` for charts `c` of `X`, `φ` of `M`
  have hinv : ContMDiffOn I I n e e.source := by
    intro q hq
    set z := e q
    have hπz : π z = q := hπ.apply_localInverseAt_of_mem hq
    set c := chartAt H z
    have hc : c = (hπ.localInverseAt z).symm ≫ₕ chartAt H (π z) := rfl
    have hq' : q ∈ (chartAt H q).source := mem_chart_source H q
    have h1 : ContMDiffAt I I n (chartAt H q) q :=
      (contMDiffOn_chart q hq').contMDiffAt ((chartAt H q).open_source.mem_nhds hq')
    have hzc : z ∈ c.source := mem_chart_source H z
    have hcz : c z = chartAt H q q := by
      rw [hc, OpenPartialHomeomorph.coe_trans, Function.comp_apply, hπ.localInverseAt_symm, hπz]
    have h2 : ContMDiffAt I I n c.symm (chartAt H q q) := by
      rw [← hcz]
      exact (contMDiffOn_chart_symm (c z) (c.map_source hzc)).contMDiffAt
        (c.open_target.mem_nhds (c.map_source hzc))
    refine (h2.comp q h1).contMDiffWithinAt.congr_of_eventuallyEq ?_ ?_
    · -- the two local inverses agree near `q`
      have hez : e q ∈ (hπ.localInverseAt z).target := hπ.self_mem_localInverseAt_target
      have hcont : ContinuousAt e q := e.continuousOn.continuousAt (e.open_source.mem_nhds hq)
      filter_upwards [nhdsWithin_le_nhds (hcont.preimage_mem_nhds
        ((hπ.localInverseAt z).open_target.mem_nhds hez)),
        nhdsWithin_le_nhds (e.open_source.mem_nhds hq),
        nhdsWithin_le_nhds ((chartAt H q).open_source.mem_nhds hq')] with w hw hws hwq
      have hπw : π (e w) = w := hπ.apply_localInverseAt_of_mem hws
      simp only [Function.comp_apply, hc, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.symm_symm, hπz]
      rw [(chartAt H q).left_inv hwq]
      have hr := (hπ.localInverseAt z).right_inv hw
      rw [hπ.localInverseAt_symm, hπw] at hr
      exact hr.symm
    · simp only [Function.comp_apply, hc, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.symm_symm, hπz]
      rw [(chartAt H q).left_inv hq']
      calc e q = z := rfl
        _ = hπ.localInverseAt z (π z) := (hπ.localInverseAt_apply_self).symm
        _ = hπ.localInverseAt z q := by rw [hπz]
  let Φ : PartialDiffeomorph I I X M n :=
    { toPartialEquiv := e.symm.toPartialEquiv
      open_source := e.open_target
      open_target := e.open_source
      contMDiffOn_toFun := by
        change ContMDiffOn I I n e.symm e.target
        rw [hπ.localInverseAt_symm]
        exact hsmooth.contMDiffOn
      contMDiffOn_invFun := hinv }
  have hΦ : (Φ : X → M) = π := hπ.localInverseAt_symm x
  have h := PartialDiffeomorph.isLocalDiffeomorphAt (I := I) (J := I) (M := X) (N := M) (n := n)
    Φ (x := x) hπ.self_mem_localInverseAt_target
  rwa [hΦ] at h

/-- **Uniqueness of the pulled-back smooth structure.** Let `π : X → M` be a local homeomorphism
into a `C^n` manifold `M` modelled on `H`, and let `X'` be a charted space modelled on `H` with a
homeomorphism `h : X' ≃ₜ X` such that `π ∘ h` is a `C^n` local diffeomorphism. Then `h` is a `C^n`
diffeomorphism onto `X` with the charted space structure pulled back along `π`. Taking for `X'` a
copy of `X` with another charted space structure and `h` the identity shows that any structure on
`X` for which `π` is a `C^n` local diffeomorphism is `C^n`-diffeomorphic to the pulled-back one
through the identity. -/
theorem exists_diffeomorph_pullbackChartedSpace [IsManifold I n M] (hπ : IsLocalHomeomorph π)
    {X' : Type*} [TopologicalSpace X'] [ChartedSpace H X'] (h : X' ≃ₜ X)
    (hπh : IsLocalDiffeomorph I I n (π ∘ h)) :
    letI := hπ.pullbackChartedSpace (H := H)
    ∃ e : X' ≃ₘ^n⟮I, I⟯ X, ⇑e = h := by
  let _ := hπ.pullbackChartedSpace (H := H)
  exact ⟨hπh.diffeomorphOfHomeomorph hπ.isLocalDiffeomorph_pullbackChartedSpace h rfl, rfl⟩

end IsLocalHomeomorph

namespace IsCoveringMap

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] [ChartedSpace H M] {π : X → M}

/-- **Smooth structure on a covering space.** Let `π : X → M` be a covering map to a Hausdorff
`C^n` manifold `M`. Then `X`, with the charted space structure pulled back along `π`, is a
Hausdorff `C^n` manifold, and `π` is a covering map that is a `C^n` local diffeomorphism. -/
theorem isManifold_t2Space_isLocalDiffeomorph [IsManifold I n M] [T2Space M]
    (hπ : IsCoveringMap π) :
    letI := hπ.isLocalHomeomorph.pullbackChartedSpace (H := H)
    IsManifold I n X ∧ T2Space X ∧ IsLocalDiffeomorph I I n π :=
  ⟨hπ.isLocalHomeomorph.isManifold_pullbackChartedSpace, hπ.t2Space,
    hπ.isLocalHomeomorph.isLocalDiffeomorph_pullbackChartedSpace⟩

end IsCoveringMap
