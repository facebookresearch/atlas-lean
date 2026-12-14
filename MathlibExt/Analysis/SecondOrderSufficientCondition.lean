/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Topology.Order.LocalExtr
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.Compact
import MathlibExt.Analysis.Calculus.StrictLocalMinHessian

/-!
# Second-order sufficient condition for a strict local minimum

Let `f : ℝⁿ → ℝ` be twice continuously differentiable on a neighborhood of `xStar`, with
vanishing first Fréchet derivative and positive definite Hessian at `xStar`. Then `xStar` is a
strict local minimum: there is `δ > 0` such that `f xStar < f x` whenever `0 < ‖x - xStar‖ < δ`.

## Main results

* `isStrictLocalMin_of_fderiv_eq_zero_of_posDef` in namespace
  `WantedExt.Analysis.SecondOrderSufficientConditionWanted`: for `f : ℝⁿ → ℝ` with
  `ContDiffAt ℝ 2 f xStar`, `fderiv ℝ f xStar = 0` and
  `0 < fderiv ℝ (fderiv ℝ f) xStar h h` for every nonzero `h`, the point `xStar` is a strict
  local minimum of `f`, and some `δ > 0` gives `f xStar < f x` whenever
  `0 < ‖x - xStar‖ < δ`.

The theorem gives the second-order sufficient condition, concluding both
`IsStrictLocalMin f xStar` and the explicit `δ`-characterization. This is a coordinate corollary of
`MetaMathlibExt.isStrictLocalMin_of_posDef_secondFDeriv`, applied to `g = f ∘ e.symm` at
`e xStar` where `e` is `EuclideanSpace.equiv`, with the continuous differentiability, first
derivative and Hessian transported along the equivalence, the strict minimum pulled back
along its homeomorphism, and the explicit `δ` extracted from the punctured-ball
neighbourhood basis.

Source: D. P. Bertsekas, *Nonlinear Programming*, MIT 6.252, Spring 2003, Lecture 2,
slide "Sufficient conditions for a local min",
https://ocw.mit.edu/courses/6-252j-nonlinear-programming-spring-2003/8bfcb0cea874f9517661e833dba7b874_6252_slides02.pdf.
The slide supplies the second-order criterion; the neighborhood formulation and vacuous
dimension-zero case follow the ATLAS page.
-/

@[expose] public section

open Filter Topology

namespace WantedExt.Analysis.SecondOrderSufficientConditionWanted

/-- **Second-order sufficient condition for a strict local minimum.** Let `f : ℝⁿ → ℝ` be
twice continuously differentiable on a neighborhood of `xStar`. If its first Fréchet derivative
at `xStar` is zero (equivalently, its gradient is zero) and its Hessian is positive definite,
then `xStar` is a strict local minimum. Explicitly, there is `δ > 0` such that
`f xStar < f x` whenever `0 < ‖x - xStar‖ < δ`. The Hessian quadratic form is expressed as
`fderiv ℝ (fderiv ℝ f) xStar h h`; no positive-dimension assumption is needed.

Source: D. P. Bertsekas, *Nonlinear Programming*, MIT 6.252, Spring 2003, Lecture 2,
slide "Sufficient conditions for a local min",
https://ocw.mit.edu/courses/6-252j-nonlinear-programming-spring-2003/8bfcb0cea874f9517661e833dba7b874_6252_slides02.pdf.
The slide supplies the second-order criterion; the neighborhood formulation and vacuous
dimension-zero case follow the ATLAS page. -/
public theorem isStrictLocalMin_of_fderiv_eq_zero_of_posDef (n : ℕ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f xStar) (hcritical : fderiv ℝ f xStar = 0)
    (hpos : ∀ h : EuclideanSpace ℝ (Fin n), h ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ f) xStar h h) :
    IsStrictLocalMin f xStar ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ x : EuclideanSpace ℝ (Fin n),
        0 < ‖x - xStar‖ → ‖x - xStar‖ < δ → f xStar < f x := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) :=
    EuclideanSpace.equiv (Fin n) ℝ
  have hg : ContDiffAt ℝ 2 (f ∘ e.symm) (e xStar) := by
    have hf' : ContDiffAt ℝ 2 f (e.symm (e xStar)) := by
      simpa [e.symm_apply_apply] using hf
    have he' : ContDiffAt ℝ 2 (⇑e.symm) (e xStar) := e.symm.contDiff.contDiffAt
    exact ContDiffAt.comp (e xStar) hf' he'
  have hstat : fderiv ℝ (f ∘ e.symm) (e xStar) = 0 := by
    have hcomp := e.symm.comp_right_fderiv (f := f) (x := e xStar)
    rw [e.symm_apply_apply, hcritical, ContinuousLinearMap.zero_comp] at hcomp
    exact hcomp
  have hpos_g : ∀ v : (Fin n → ℝ), v ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (f ∘ e.symm)) (e xStar) v v := by
    intro v hv
    have hev_ne : e.symm v ≠ 0 := by
      intro hcon
      apply hv
      have h1 : e (e.symm v) = e 0 := by rw [hcon]
      rw [e.apply_symm_apply, map_zero] at h1
      exact h1
    have h_within := ContinuousLinearEquiv.iteratedFDerivWithin_comp_right
      (g := e.symm) (f := f) (s := Set.univ) (x := e xStar) uniqueDiffOn_univ
      (Set.mem_univ _) 2
    simp only [Set.preimage_univ, e.symm_apply_apply, iteratedFDerivWithin_univ] at h_within
    have h_iter : iteratedFDeriv ℝ 2 (f ∘ e.symm) (e xStar)
        = (iteratedFDeriv ℝ 2 f xStar).compContinuousLinearMap
          (fun _ => (e.symm : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))) := h_within
    have h_eq : fderiv ℝ (fderiv ℝ (f ∘ e.symm)) (e xStar) v v
        = fderiv ℝ (fderiv ℝ f) xStar (e.symm v) (e.symm v) := by
      have h1 := iteratedFDeriv_two_apply (𝕜 := ℝ) (f ∘ e.symm) (e xStar) ![v, v]
      have h2 := iteratedFDeriv_two_apply (𝕜 := ℝ) f xStar
        (fun i : Fin 2 => e.symm (![v, v] i))
      have hcomp_apply : ((iteratedFDeriv ℝ 2 f xStar).compContinuousLinearMap
          (fun _ => (e.symm : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)))) ![v, v]
          = iteratedFDeriv ℝ 2 f xStar (fun i : Fin 2 => e.symm (![v, v] i)) :=
        ContinuousMultilinearMap.compContinuousLinearMap_apply _ _ _
      have hcongr := congrArg (fun B => B ![v, v]) h_iter
      rw [hcomp_apply] at hcongr
      have h1' : iteratedFDeriv ℝ 2 (f ∘ e.symm) (e xStar) ![v, v]
          = fderiv ℝ (fderiv ℝ (f ∘ e.symm)) (e xStar) v v := by
        simpa using h1
      have h2' : iteratedFDeriv ℝ 2 f xStar (fun i : Fin 2 => e.symm (![v, v] i))
          = fderiv ℝ (fderiv ℝ f) xStar (e.symm v) (e.symm v) := by
        simpa using h2
      exact h1'.symm.trans (hcongr.trans h2')
    rw [h_eq]
    exact hpos _ hev_ne
  have hstrict_g : IsStrictLocalMin (f ∘ e.symm) (e xStar) :=
    MetaMathlibExt.isStrictLocalMin_of_posDef_secondFDeriv hg hstat hpos_g
  have hstrict_f : IsStrictLocalMin f xStar := by
    let eH : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) := e.toHomeomorph
    have h_map : Filter.map eH (𝓝[≠] xStar) = 𝓝[≠] (eH xStar) :=
      eH.map_punctured_nhds_eq xStar
    have heH_eq : eH xStar = e xStar := rfl
    have heH_apply : ∀ x : EuclideanSpace ℝ (Fin n), eH x = e x := fun _ => rfl
    rw [heH_eq] at h_map
    have h_ev : ∀ᶠ y in Filter.map eH (𝓝[≠] xStar),
        (f ∘ e.symm) (e xStar) < (f ∘ e.symm) y := by
      rw [h_map]
      exact hstrict_g
    rw [Filter.eventually_map] at h_ev
    have h_simp : ∀ᶠ x in 𝓝[≠] xStar, f xStar < f x := by
      have h1 : ∀ x : EuclideanSpace ℝ (Fin n),
          (f ∘ e.symm) (e xStar) < (f ∘ e.symm) (eH x) → f xStar < f x := by
        intro x hx
        simpa [Function.comp_apply, heH_apply, e.symm_apply_apply] using hx
      exact h_ev.mono h1
    exact h_simp
  have hdelta : ∃ δ : ℝ, 0 < δ ∧ ∀ x : EuclideanSpace ℝ (Fin n),
      0 < ‖x - xStar‖ → ‖x - xStar‖ < δ → f xStar < f x := by
    have h_ev : ∀ᶠ x in 𝓝[≠] xStar, f xStar < f x := hstrict_f
    rw [Metric.nhdsWithin_basis_ball.eventually_iff] at h_ev
    obtain ⟨δ, hδpos, hδ⟩ := h_ev
    refine ⟨δ, hδpos, fun x hx0 hxδ => ?_⟩
    have hdist : dist x xStar < δ := by
      rw [dist_eq_norm]
      exact hxδ
    have hball : x ∈ Metric.ball xStar δ := Metric.mem_ball.mpr hdist
    have hne : x ∈ ({xStar} : Set (EuclideanSpace ℝ (Fin n)))ᶜ := by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro hcon
      rw [hcon, sub_self, norm_zero] at hx0
      exact lt_irrefl _ hx0
    exact hδ ⟨hball, hne⟩
  exact ⟨hstrict_f, hdelta⟩

end WantedExt.Analysis.SecondOrderSufficientConditionWanted
