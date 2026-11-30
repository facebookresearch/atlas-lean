/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Topology.Compactification.OnePoint.Basic

import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# The Riemann sphere as a complex manifold

The Riemann sphere is the one-point compactification `OnePoint ℂ` of `ℂ`. It is covered by two
charts to `ℂ`:

* `RiemannSphere.chartCoe`, defined off `∞`, sending `↑z` to `z`;
* `RiemannSphere.chartInfty`, defined off `↑0`, sending `↑z` to `z⁻¹` and `∞` to `0`; its inverse
  sends `w ≠ 0` to `↑w⁻¹` and `0` to `∞`.

Both transition maps are `z ↦ z⁻¹` on `{z | z ≠ 0}`, which is analytic, so these two charts make
`OnePoint ℂ` an analytic complex manifold of dimension one (`OnePoint.instChartedSpaceComplex`,
`OnePoint.instIsManifoldComplex`). It is
compact, Hausdorff and connected by Mathlib's instances for `OnePoint`, and second countable
(`OnePoint.instSecondCountableTopologyComplex`).

The inclusion `(↑) : ℂ → OnePoint ℂ` and the map `w ↦ ↑w⁻¹` (sending `0` to `∞`) are analytic
(`RiemannSphere.contMDiff_coe`, `RiemannSphere.contMDiff_invCoe`), and so is the inversion of the
sphere exchanging `0` and `∞` (`RiemannSphere.contMDiff_inv`).

## Implementation notes

The charted-space and manifold instances are global. A charted-space structure on `OnePoint ℂ`
for another model space, assumed as a hypothesis (for instance
`[ChartedSpace (EuclideanSpace ℂ (Fin 1)) (OnePoint ℂ)]`), stays usable alongside them, and the
instances of this file still resolve in its presence (see the tests).

## References

* R. Miranda, *Algebraic Curves and Riemann Surfaces*, Graduate Studies in Mathematics 5,
  American Mathematical Society, 1995, Chapter I, Section 2, the projective line as a compact
  Riemann surface.
* The two charts and the proof that they form an analytic atlas are adapted from a Lean
  formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Set Filter OnePoint
open scoped Manifold Topology ContDiff

namespace RiemannSphere

/-- The chart of the Riemann sphere on the finite part `{∞}ᶜ`: it sends `↑z` to `z` (and `∞`,
outside its source, to `0`), with inverse the inclusion `(↑) : ℂ → OnePoint ℂ`. -/
noncomputable def chartCoe : OpenPartialHomeomorph (OnePoint ℂ) ℂ where
  toFun p := p.elim 0 id
  invFun z := z
  source := {OnePoint.infty}ᶜ
  target := univ
  map_source' _ _ := mem_univ _
  map_target' z _ := coe_ne_infty z
  left_inv' p hp := by
    induction p using OnePoint.rec with
    | infty => exact absurd rfl hp
    | coe z => rfl
  right_inv' _ _ := rfl
  open_source := isClosed_singleton.isOpen_compl
  open_target := isOpen_univ
  continuousOn_toFun p hp := by
    induction p using OnePoint.rec with
    | infty => exact absurd rfl hp
    | coe z =>
      refine (OnePoint.continuousAt_coe.mpr ?_).continuousWithinAt
      exact continuousAt_id
  continuousOn_invFun := continuous_coe.continuousOn

/-- The inverse of the chart at `∞`: it sends `0` to `∞` and `w ≠ 0` to `↑w⁻¹`. -/
noncomputable def invCoe (w : ℂ) : OnePoint ℂ :=
  if w = 0 then OnePoint.infty else ((w⁻¹ : ℂ) : OnePoint ℂ)

/-- `invCoe` sends `0` to `∞`. -/
@[simp]
theorem invCoe_zero : invCoe 0 = OnePoint.infty := ite_eq_left rfl

/-- `invCoe` sends `w ≠ 0` to `↑w⁻¹`. -/
theorem invCoe_of_ne_zero {w : ℂ} (hw : w ≠ 0) : invCoe w = ((w⁻¹ : ℂ) : OnePoint ℂ) :=
  ite_eq_right hw

private theorem tendsto_inv_coclosedCompact :
    Tendsto (fun z : ℂ ↦ z⁻¹) (coclosedCompact ℂ) (𝓝 0) := by
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
  exact tendsto_inv₀_cobounded

/-- The inverse `invCoe` of the chart at `∞` is continuous. -/
theorem continuous_invCoe : Continuous invCoe := by
  refine continuous_iff_continuousAt.mpr fun w ↦ ?_
  by_cases hw : w = 0
  · subst hw
    rw [continuousAt_iff_punctured_nhds, invCoe_zero]
    have h : Tendsto (fun v : ℂ ↦ ((v⁻¹ : ℂ) : OnePoint ℂ)) (𝓝[≠] 0) (𝓝 OnePoint.infty) := by
      refine tendsto_coe_infty.comp ?_
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_nhdsNE_zero
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact (invCoe_of_ne_zero hv).symm
  · refine (continuous_coe.continuousAt.comp (continuousAt_inv₀ hw)).congr ?_
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hw] with v hv
    exact (invCoe_of_ne_zero hv).symm

/-- The chart of the Riemann sphere at `∞`, defined on `{↑0}ᶜ`: it sends `↑z` to `z⁻¹` and `∞` to
`0` (and `↑0`, outside its source, to `0`), with inverse `invCoe`. -/
noncomputable def chartInfty : OpenPartialHomeomorph (OnePoint ℂ) ℂ where
  toFun p := p.elim 0 (·⁻¹)
  invFun := invCoe
  source := {((0 : ℂ) : OnePoint ℂ)}ᶜ
  target := univ
  map_source' _ _ := mem_univ _
  map_target' w _ := by
    by_cases hw : w = 0
    · simp [hw]
    · rw [mem_compl_singleton_iff, invCoe_of_ne_zero hw, Ne, coe_injective.eq_iff]
      exact inv_ne_zero hw
  left_inv' p hp := by
    induction p using OnePoint.rec with
    | infty => exact invCoe_zero
    | coe z =>
      have hz : z ≠ 0 := fun h ↦ hp (by rw [h]; rfl)
      change invCoe z⁻¹ = z
      rw [invCoe_of_ne_zero (inv_ne_zero hz), inv_inv]
  right_inv' w _ := by
    by_cases hw : w = 0
    · subst hw
      rw [invCoe_zero]
      rfl
    · rw [invCoe_of_ne_zero hw]
      exact inv_inv w
  open_source := isClosed_singleton.isOpen_compl
  open_target := isOpen_univ
  continuousOn_toFun p hp := by
    induction p using OnePoint.rec with
    | infty =>
      refine (OnePoint.continuousAt_infty'.mpr ?_).continuousWithinAt
      exact tendsto_inv_coclosedCompact
    | coe z =>
      have hz : z ≠ 0 := fun h ↦ hp (by rw [h]; rfl)
      refine (OnePoint.continuousAt_coe.mpr ?_).continuousWithinAt
      exact continuousAt_inv₀ hz
  continuousOn_invFun := continuous_invCoe.continuousOn

/-- The finite chart sends `↑z` to `z`. -/
@[simp]
theorem chartCoe_coe (z : ℂ) : chartCoe z = z := rfl

/-- The inverse of the finite chart is the inclusion `(↑) : ℂ → OnePoint ℂ`. -/
@[simp]
theorem chartCoe_symm_apply (z : ℂ) : chartCoe.symm z = z := rfl

/-- The source of the finite chart is `{∞}ᶜ`. -/
@[simp]
theorem chartCoe_source : chartCoe.source = {OnePoint.infty}ᶜ := rfl

/-- The target of the finite chart is all of `ℂ`. -/
@[simp]
theorem chartCoe_target : chartCoe.target = univ := rfl

/-- The chart at `∞` sends `↑z` to `z⁻¹` (in particular `↑0` to `0`, outside its source). -/
@[simp]
theorem chartInfty_coe (z : ℂ) : chartInfty z = z⁻¹ := rfl

/-- The chart at `∞` sends `∞` to `0`. -/
@[simp]
theorem chartInfty_infty : chartInfty OnePoint.infty = 0 := rfl

/-- The inverse of the chart at `∞` is `invCoe`. -/
@[simp]
theorem chartInfty_symm_apply (w : ℂ) : chartInfty.symm w = invCoe w := rfl

/-- The source of the chart at `∞` is `{↑0}ᶜ`. -/
@[simp]
theorem chartInfty_source : chartInfty.source = {((0 : ℂ) : OnePoint ℂ)}ᶜ := rfl

/-- The target of the chart at `∞` is all of `ℂ`. -/
@[simp]
theorem chartInfty_target : chartInfty.target = univ := rfl

end RiemannSphere

open RiemannSphere in
/-- The charted-space structure on the Riemann sphere `OnePoint ℂ` given by the two charts
`RiemannSphere.chartCoe` and `RiemannSphere.chartInfty`: the chart at `∞` is `chartInfty` and the
chart at every finite point is `chartCoe`. -/
noncomputable instance OnePoint.instChartedSpaceComplex : ChartedSpace ℂ (OnePoint ℂ) where
  atlas := {chartCoe, chartInfty}
  chartAt p := p.elim chartInfty fun _ ↦ chartCoe
  mem_chart_source p := by
    induction p using OnePoint.rec with
    | infty => exact mem_compl_singleton_iff.mpr (coe_ne_infty 0).symm
    | coe z => exact mem_compl_singleton_iff.mpr (coe_ne_infty z)
  chart_mem_atlas p := by
    induction p using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe z => exact Or.inl rfl

namespace RiemannSphere

/-- The preferred chart at `∞` is `chartInfty`. -/
@[simp]
theorem chartAt_infty : chartAt ℂ (OnePoint.infty : OnePoint ℂ) = chartInfty := rfl

/-- The preferred chart at every finite point is `chartCoe`. -/
@[simp]
theorem chartAt_coe (z : ℂ) : chartAt ℂ (z : OnePoint ℂ) = chartCoe := rfl

/-- The atlas of the Riemann sphere consists of the two charts `chartCoe` and `chartInfty`. -/
theorem atlas_eq : atlas ℂ (OnePoint ℂ) = {chartCoe, chartInfty} := rfl

/-- A transition map of the Riemann sphere is either the identity on its source or `z ↦ z⁻¹` on its
source, which avoids `0`. -/
private theorem contDiffOn_transition {e e' : OpenPartialHomeomorph (OnePoint ℂ) ℂ}
    (he : e ∈ atlas ℂ (OnePoint ℂ)) (he' : e' ∈ atlas ℂ (OnePoint ℂ)) :
    ContDiffOn ℂ ω (e.symm ≫ₕ e') (e.symm ≫ₕ e').source := by
  rw [atlas_eq, mem_insert_iff, mem_singleton_iff] at he he'
  have hid : ∀ f : OpenPartialHomeomorph (OnePoint ℂ) ℂ,
      ContDiffOn ℂ ω (f.symm ≫ₕ f) (f.symm ≫ₕ f).source := fun f ↦
    contDiffOn_id.congr fun z hz ↦ f.right_inv hz.1
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · exact hid _
  · refine (contDiffOn_inv ℂ).congr_mono (fun z hz ↦ ?_) fun z hz ↦ ?_
    · rfl
    · simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        chartCoe_target, chartInfty_source, univ_inter, mem_preimage, chartCoe_symm_apply,
        mem_compl_singleton_iff, Ne, coe_injective.eq_iff] at hz
      exact hz
  · refine (contDiffOn_inv ℂ).congr_mono (fun w hw ↦ ?_) fun w hw ↦ ?_
    · have hw0 : w ≠ 0 := by
        simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
          chartInfty_target, chartCoe_source, univ_inter, mem_preimage, chartInfty_symm_apply,
          mem_compl_singleton_iff] at hw
        exact fun h ↦ hw (by rw [h]; exact invCoe_zero)
      change chartCoe (invCoe w) = w⁻¹
      rw [invCoe_of_ne_zero hw0]
      rfl
    · simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        chartInfty_target, chartCoe_source, univ_inter, mem_preimage, chartInfty_symm_apply,
        mem_compl_singleton_iff] at hw
      exact fun h ↦ hw (by rw [h]; exact invCoe_zero)
  · exact hid _

end RiemannSphere

/-- The Riemann sphere `OnePoint ℂ`, with the charts `RiemannSphere.chartCoe` and
`RiemannSphere.chartInfty`, is an analytic complex manifold modelled on `ℂ`: both transition maps
are `z ↦ z⁻¹` on `{z | z ≠ 0}`. -/
instance OnePoint.instIsManifoldComplex : IsManifold 𝓘(ℂ) ω (OnePoint ℂ) :=
  isManifold_of_contDiffOn 𝓘(ℂ) ω (OnePoint ℂ) fun e e' he he' ↦ by
    simpa using RiemannSphere.contDiffOn_transition he he'

/-- The Riemann sphere `OnePoint ℂ` is second countable. -/
instance OnePoint.instSecondCountableTopologyComplex : SecondCountableTopology (OnePoint ℂ) :=
  ChartedSpace.secondCountable_of_sigmaCompact ℂ (OnePoint ℂ)

namespace RiemannSphere

/-- The extended chart at `∞` sends `↑z` to `z⁻¹`. -/
@[simp]
theorem extChartAt_infty_coe (z : ℂ) :
    extChartAt 𝓘(ℂ) (OnePoint.infty : OnePoint ℂ) z = z⁻¹ := rfl

/-- The extended chart at `∞` sends `∞` to `0`. -/
@[simp]
theorem extChartAt_infty_infty :
    extChartAt 𝓘(ℂ) (OnePoint.infty : OnePoint ℂ) OnePoint.infty = 0 := rfl

/-- The inverse of the extended chart at `∞` is `invCoe`. -/
@[simp]
theorem extChartAt_infty_symm_apply (w : ℂ) :
    (extChartAt 𝓘(ℂ) (OnePoint.infty : OnePoint ℂ)).symm w = invCoe w := rfl

/-- The extended chart at a finite point sends `↑w` to `w`. -/
@[simp]
theorem extChartAt_coe_coe (z w : ℂ) : extChartAt 𝓘(ℂ) (z : OnePoint ℂ) w = w := rfl

/-- The inverse of the extended chart at a finite point is the inclusion `(↑) : ℂ → OnePoint ℂ`. -/
@[simp]
theorem extChartAt_coe_symm_apply (z w : ℂ) :
    (extChartAt 𝓘(ℂ) (z : OnePoint ℂ)).symm w = w := rfl

/-- The inclusion `(↑) : ℂ → OnePoint ℂ` of `ℂ` into the Riemann sphere is analytic. -/
theorem contMDiff_coe : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω ((↑) : ℂ → OnePoint ℂ) := by
  have h := contMDiffOn_chart_symm (I := 𝓘(ℂ)) (n := ω) (x := ((0 : ℂ) : OnePoint ℂ))
  rw [chartAt_coe, chartCoe_target, contMDiffOn_univ] at h
  exact h

/-- The map `invCoe : ℂ → OnePoint ℂ`, sending `0` to `∞` and `w ≠ 0` to `↑w⁻¹`, is analytic. -/
theorem contMDiff_invCoe : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω invCoe := by
  have h := contMDiffOn_chart_symm (I := 𝓘(ℂ)) (n := ω) (x := (OnePoint.infty : OnePoint ℂ))
  rw [chartAt_infty, chartInfty_target, contMDiffOn_univ] at h
  exact h

/-- The inversion of the Riemann sphere: it exchanges `0` and `∞` and sends `↑z` to `↑z⁻¹` for
`z ≠ 0`. -/
noncomputable def inv (p : OnePoint ℂ) : OnePoint ℂ := p.elim ((0 : ℂ) : OnePoint ℂ) invCoe

/-- The inversion of the Riemann sphere sends `∞` to `0`. -/
@[simp]
theorem inv_infty : inv OnePoint.infty = ((0 : ℂ) : OnePoint ℂ) := rfl

/-- The inversion of the Riemann sphere sends `↑z` to `invCoe z`: `∞` if `z = 0`, else `↑z⁻¹`. -/
@[simp]
theorem inv_coe (z : ℂ) : inv (z : OnePoint ℂ) = invCoe z := rfl

/-- The inversion of the Riemann sphere, exchanging `0` and `∞`, is analytic. -/
theorem contMDiff_inv : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω inv := by
  have h₁ : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω inv {OnePoint.infty}ᶜ := by
    have h := ContMDiff.comp_contMDiffOn contMDiff_invCoe
      (contMDiffOn_chart (I := 𝓘(ℂ)) (n := ω) (x := ((0 : ℂ) : OnePoint ℂ)))
    rw [chartAt_coe, chartCoe_source] at h
    refine h.congr fun p hp ↦ ?_
    induction p using OnePoint.rec with
    | infty => exact absurd rfl hp
    | coe z => rfl
  have h₂ : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω inv {((0 : ℂ) : OnePoint ℂ)}ᶜ := by
    have h := ContMDiff.comp_contMDiffOn contMDiff_coe
      (contMDiffOn_chart (I := 𝓘(ℂ)) (n := ω) (x := (OnePoint.infty : OnePoint ℂ)))
    rw [chartAt_infty, chartInfty_source] at h
    refine h.congr fun p hp ↦ ?_
    induction p using OnePoint.rec with
    | infty => rfl
    | coe z =>
      have hz : z ≠ 0 := fun h ↦ hp (by rw [h]; rfl)
      exact invCoe_of_ne_zero hz
  intro p
  induction p using OnePoint.rec with
  | infty =>
    exact h₂.contMDiffAt (isClosed_singleton.isOpen_compl.mem_nhds
      (mem_compl_singleton_iff.mpr (coe_ne_infty 0).symm))
  | coe z =>
    exact h₁.contMDiffAt (isClosed_singleton.isOpen_compl.mem_nhds
      (mem_compl_singleton_iff.mpr (coe_ne_infty z)))

end RiemannSphere
