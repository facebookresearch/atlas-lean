/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.Instances.ComplexTorus

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Holomorphic maps between complex tori

Let `L₁` and `L₂` be period pairs. This file shows that every holomorphic map
`F : ℂ ⧸ L₁.lattice → ℂ ⧸ L₂.lattice` between the corresponding complex tori is induced by an
affine map `z ↦ γ * z + a` of `ℂ` with `γ * w ∈ L₂.lattice` for every `w ∈ L₁.lattice`, and
conversely.

* `PeriodPair.mulAddMap γ a h`: the map of complex tori induced by `z ↦ γ * z + a`, for `γ` with
  `γ * w ∈ L₂.lattice` for all `w ∈ L₁.lattice` (`h`). It is analytic
  (`PeriodPair.contMDiff_mulAddMap`), since a map out of a complex torus is `C^n` as soon as its
  composite with the quotient map is (`PeriodPair.contMDiff_of_comp_mk`).
* `PeriodPair.exists_eq_mulAddMap`: every holomorphic map `F` between complex tori, i.e. every `F`
  with `MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F`, is of the form `PeriodPair.mulAddMap γ a h`.
* `PeriodPair.exists_eq_mulAddMap_zero` and `PeriodPair.exists_addMonoidHom_eq`: a holomorphic map
  between complex tori sending `0` to `0` is induced by `z ↦ γ * z`, and is a group homomorphism.

The criterion for such a map to be an isomorphism (`γ * L₁.lattice = L₂.lattice`) is not covered,
nor is the equality, for a nonconstant holomorphic map fixing the origin, between its degree and
the order of its kernel.

The proof lifts `F ∘ (↑)` through the covering map `ℂ → ℂ ⧸ L₂.lattice` to an entire function
`G` (`PeriodPair.exists_differentiable_lift`). For `w ∈ L₁.lattice`, the continuous function
`z ↦ G (z + w) - G z` takes values in `L₂.lattice`, hence is constant, so the derivative of `G` is
an `L₁.lattice`-periodic entire function. It is therefore bounded, hence constant by Liouville's
theorem, and `G` is affine.

## References

* R. Miranda, *Algebraic Curves and Riemann Surfaces*, Graduate Studies in Mathematics 5,
  American Mathematical Society, 1995, Chapter III, Section 1 (holomorphic maps between complex
  tori).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace PeriodPair

variable {L₁ L₂ : PeriodPair}

/-! ### The maps induced by affine maps of `ℂ` -/

/-- The map of complex tori `ℂ ⧸ L₁.lattice → ℂ ⧸ L₂.lattice` induced by `z ↦ γ * z + a`, for `γ`
with `γ * w ∈ L₂.lattice` for all `w ∈ L₁.lattice`. -/
def mulAddMap (γ a : ℂ) (h : ∀ w ∈ L₁.lattice, γ * w ∈ L₂.lattice) :
    ℂ ⧸ L₁.lattice → ℂ ⧸ L₂.lattice :=
  fun q ↦ L₁.lattice.mapQ L₂.lattice (LinearMap.mulLeft ℤ γ) (fun w hw ↦ h w hw) q +
    Submodule.Quotient.mk a

@[simp]
theorem mulAddMap_mk (γ a : ℂ) (h : ∀ w ∈ L₁.lattice, γ * w ∈ L₂.lattice) (z : ℂ) :
    mulAddMap γ a h (Submodule.Quotient.mk z) = Submodule.Quotient.mk (γ * z + a) := by
  rw [Submodule.Quotient.mk_add]
  rfl

/-- A map out of the one-dimensional complex torus `ℂ ⧸ L₁.lattice` into a manifold modelled on a
complex normed space is `C^n` as soon as its composite with the quotient map `ℂ → ℂ ⧸ L₁.lattice`
is. -/
theorem contMDiff_of_comp_mk {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace H] {I : ModelWithCorners ℂ E H} [TopologicalSpace M] [ChartedSpace H M]
    {n : WithTop ℕ∞} {g : ℂ ⧸ L₁.lattice → M}
    (hg : ContMDiff 𝓘(ℂ) I n (g ∘ Submodule.Quotient.mk)) : ContMDiff 𝓘(ℂ) I n g := by
  intro q
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective L₁.lattice q
  set ψ := L₁.isLocalHomeomorph_mk.localInverseAt x
  have hx : (Submodule.Quotient.mk x : ℂ ⧸ L₁.lattice) ∈ ψ.source :=
    L₁.isLocalHomeomorph_mk.apply_self_mem_localInverseAt_source
  have hψ : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) n ψ (Submodule.Quotient.mk x) :=
    ((L₁.contMDiffOn_localInverseAt x).contMDiffAt (ψ.open_source.mem_nhds hx)).of_le le_top
  refine ((hg (ψ (Submodule.Quotient.mk x))).comp _ hψ).congr_of_eventuallyEq ?_
  filter_upwards [ψ.open_source.mem_nhds hx] with p hp
  change g p = g (Submodule.Quotient.mk (ψ p))
  rw [L₁.isLocalHomeomorph_mk.apply_localInverseAt_of_mem hp]

/-- The map of complex tori induced by an affine map `z ↦ γ * z + a` of `ℂ`, where
`γ * w ∈ L₂.lattice` for every `w ∈ L₁.lattice`, is analytic. -/
theorem contMDiff_mulAddMap (γ a : ℂ) (h : ∀ w ∈ L₁.lattice, γ * w ∈ L₂.lattice) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (mulAddMap γ a h) := by
  refine contMDiff_of_comp_mk ?_
  have : mulAddMap γ a h ∘ Submodule.Quotient.mk =
      (Submodule.Quotient.mk : ℂ → ℂ ⧸ L₂.lattice) ∘ fun z ↦ γ * z + a := by
    ext z
    simp
  rw [this]
  exact L₂.contMDiff_mk.comp (contDiff_const.mul contDiff_id |>.add contDiff_const).contMDiff

/-! ### Lifting holomorphic maps -/

/-- A continuous function on `ℂ` with values in the lattice of a period pair is constant. -/
private theorem apply_eq_of_continuous_mem_lattice (L : PeriodPair) {f : ℂ → ℂ}
    (hf : Continuous f) (hfL : ∀ z, f z ∈ L.lattice) (z w : ℂ) : f z = f w :=
  ((IsLocallyConstant.iff_eventually_eq f).2 fun z ↦
    L.eventually_eq_of_continuousOn_mem_lattice isOpen_univ hf.continuousOn (fun z _ ↦ hfL z)
      (mem_univ z)).apply_eq_of_preconnectedSpace z w

/-- A holomorphic map `F` between the one-dimensional complex tori `ℂ ⧸ L₁.lattice` and
`ℂ ⧸ L₂.lattice` lifts, through the quotient maps, to an entire function `G : ℂ → ℂ`. -/
theorem exists_differentiable_lift {F : ℂ ⧸ L₁.lattice → ℂ ⧸ L₂.lattice}
    (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
      ∀ z, (Submodule.Quotient.mk (G z) : ℂ ⧸ L₂.lattice) = F (Submodule.Quotient.mk z) := by
  -- A continuous lift through the covering map `ℂ → ℂ ⧸ L₂.lattice`.
  have hFc : Continuous fun z : ℂ ↦ F (Submodule.Quotient.mk z) :=
    hF.continuous.comp continuous_quotient_mk'
  obtain ⟨e₀, he₀⟩ := Submodule.Quotient.mk_surjective L₂.lattice (F (Submodule.Quotient.mk 0))
  obtain ⟨G, ⟨-, hG⟩, -⟩ :=
    L₂.isAddQuotientCoveringMap_mk.isCoveringMap.existsUnique_continuousMap_lifts ⟨_, hFc⟩ 0 e₀
      he₀
  have hG' (z : ℂ) : (Submodule.Quotient.mk (G z) : ℂ ⧸ L₂.lattice) =
      F (Submodule.Quotient.mk z) := congrFun hG z
  refine ⟨G, fun z₀ ↦ ?_, hG'⟩
  -- Near `z₀`, `G` differs by a constant from `ψ ∘ F ∘ (↑)`, for a local inverse `ψ` of the
  -- quotient map of `L₂.lattice`.
  set ψ := L₂.isLocalHomeomorph_mk.localInverseAt (G z₀)
  have hψs : F (Submodule.Quotient.mk z₀) ∈ ψ.source := by
    rw [← hG']
    exact L₂.isLocalHomeomorph_mk.apply_self_mem_localInverseAt_source
  set U := (fun z : ℂ ↦ F (Submodule.Quotient.mk z)) ⁻¹' ψ.source
  have hU : IsOpen U := ψ.open_source.preimage hFc
  have hρc : ContinuousOn (fun z ↦ ψ (F (Submodule.Quotient.mk z))) U :=
    ψ.continuousOn.comp hFc.continuousOn fun _ hz ↦ hz
  have hρ (z : ℂ) (hz : z ∈ U) : G z - ψ (F (Submodule.Quotient.mk z)) ∈ L₂.lattice := by
    rw [← Submodule.Quotient.eq, L₂.isLocalHomeomorph_mk.apply_localInverseAt_of_mem hz, hG']
  have hev := L₂.eventually_eq_of_continuousOn_mem_lattice hU (G.continuous.continuousOn.sub hρc)
    hρ hψs
  have hdiff : DifferentiableAt ℂ (fun z ↦ ψ (F (Submodule.Quotient.mk z))) z₀ := by
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ψ (F (Submodule.Quotient.mk z₀)) :=
      ((L₂.contMDiffOn_localInverseAt (G z₀)).contMDiffAt
        (ψ.open_source.mem_nhds hψs)).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z : ℂ ↦ F (Submodule.Quotient.mk z)) z₀ :=
      (hF _).comp z₀ ((L₁.contMDiff_mk z₀).mdifferentiableAt (by simp))
    exact mdifferentiableAt_iff_differentiableAt.1 (h1.comp z₀ h2)
  refine (hdiff.add_const (G z₀ - ψ (F (Submodule.Quotient.mk z₀)))).congr_of_eventuallyEq ?_
  filter_upwards [hev] with z hz
  have hz' : G z - ψ (F (Submodule.Quotient.mk z)) =
      G z₀ - ψ (F (Submodule.Quotient.mk z₀)) := hz
  linear_combination hz'

/-! ### Holomorphic maps are affine -/

/-- **Holomorphic maps between complex tori are affine.** Every holomorphic map
`F : ℂ ⧸ L₁.lattice → ℂ ⧸ L₂.lattice` is induced by an affine map `z ↦ γ * z + a` of `ℂ` with
`γ * w ∈ L₂.lattice` for every `w ∈ L₁.lattice`. -/
theorem exists_eq_mulAddMap {F : ℂ ⧸ L₁.lattice → ℂ ⧸ L₂.lattice}
    (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) :
    ∃ (γ a : ℂ) (h : ∀ w ∈ L₁.lattice, γ * w ∈ L₂.lattice), F = mulAddMap γ a h := by
  obtain ⟨G, hGd, hG⟩ := exists_differentiable_lift hF
  have hGc : Continuous G := hGd.continuous
  -- Translating by a period of `L₁` changes `G` by a constant period of `L₂`.
  have hmem (w : ℂ) (hw : w ∈ L₁.lattice) (z : ℂ) : G (z + w) - G z ∈ L₂.lattice := by
    rw [← Submodule.Quotient.eq, hG, hG]
    exact congrArg F ((Submodule.Quotient.eq _).2 (by simpa using hw))
  have hshift (w : ℂ) (hw : w ∈ L₁.lattice) (z : ℂ) : G (z + w) = G z + (G w - G 0) := by
    have := apply_eq_of_continuous_mem_lattice L₂ (f := fun z ↦ G (z + w) - G z)
      ((hGc.comp (continuous_id.add continuous_const)).sub hGc) (hmem w hw) z 0
    simp only [zero_add] at this
    linear_combination this
  -- Hence the derivative of `G` is periodic, bounded, and constant by Liouville's theorem.
  have hper (z w : ℂ) (hw : w ∈ L₁.lattice) : deriv G (z + w) = deriv G z := by
    have hfun : (fun z ↦ G (z + w)) = fun z ↦ G z + (G w - G 0) := funext (hshift w hw)
    rw [← deriv_comp_add_const, hfun, deriv_add_const]
  have hbdd : Bornology.IsBounded (range (deriv G)) :=
    (IsZLattice.isCompact_range_of_periodic L₁.lattice _ hGd.deriv.continuous hper).isBounded
  set γ := deriv G 0
  have hγ (z : ℂ) : deriv G z = γ := hGd.deriv.apply_eq_apply_of_bounded hbdd z 0
  -- So `G z = γ * z + G 0`.
  have haff (z : ℂ) : G z = γ * z + G 0 := by
    have hlin (z : ℂ) : HasDerivAt (fun z : ℂ ↦ γ * z) γ z := by
      simpa using (hasDerivAt_id z).const_mul γ
    have hd : Differentiable ℂ fun z ↦ G z - γ * z :=
      hGd.sub fun z ↦ (hlin z).differentiableAt
    have := is_const_of_deriv_eq_zero hd (fun z ↦ by
      have h : HasDerivAt (fun z ↦ G z - γ * z) (deriv G z - γ) z :=
        (hGd z).hasDerivAt.sub (hlin z)
      rw [h.deriv, hγ, sub_self]) z 0
    simp only [mul_zero, sub_zero] at this
    linear_combination this
  refine ⟨γ, G 0, fun w hw ↦ ?_, ?_⟩
  · have := hmem w hw 0
    rwa [zero_add, haff w, add_sub_cancel_right] at this
  · funext q
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective L₁.lattice q
    rw [mulAddMap_mk, ← hG, haff]

/-- A holomorphic map between complex tori sending `0` to `0` is induced by a linear map
`z ↦ γ * z` of `ℂ` with `γ * w ∈ L₂.lattice` for every `w ∈ L₁.lattice`. -/
theorem exists_eq_mulAddMap_zero {F : ℂ ⧸ L₁.lattice → ℂ ⧸ L₂.lattice}
    (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) (h0 : F 0 = 0) :
    ∃ (γ : ℂ) (h : ∀ w ∈ L₁.lattice, γ * w ∈ L₂.lattice), F = mulAddMap γ 0 h := by
  obtain ⟨γ, a, h, rfl⟩ := exists_eq_mulAddMap hF
  have ha : a ∈ L₂.lattice := by
    rw [← Submodule.Quotient.mk_eq_zero, ← h0, ← Submodule.Quotient.mk_zero, mulAddMap_mk]
    simp
  refine ⟨γ, h, funext fun q ↦ ?_⟩
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective L₁.lattice q
  rw [mulAddMap_mk, mulAddMap_mk, add_zero, Submodule.Quotient.eq]
  simpa using ha

/-- A holomorphic map between the one-dimensional complex tori `ℂ ⧸ L₁.lattice` and
`ℂ ⧸ L₂.lattice` sending `0` to `0` is a group homomorphism. -/
theorem exists_addMonoidHom_eq {F : ℂ ⧸ L₁.lattice → ℂ ⧸ L₂.lattice}
    (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) (h0 : F 0 = 0) :
    ∃ φ : ℂ ⧸ L₁.lattice →+ ℂ ⧸ L₂.lattice, ⇑φ = F := by
  obtain ⟨γ, h, rfl⟩ := exists_eq_mulAddMap_zero hF h0
  refine ⟨(L₁.lattice.mapQ L₂.lattice (LinearMap.mulLeft ℤ γ) fun w hw ↦ h w hw).toAddMonoidHom,
    funext fun q ↦ ?_⟩
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective L₁.lattice q
  rw [mulAddMap_mk, add_zero]
  rfl

end PeriodPair
