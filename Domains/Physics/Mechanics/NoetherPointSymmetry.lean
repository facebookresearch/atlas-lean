/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-! # Noether's theorem for point symmetries of a mechanical Lagrangian

Along a solution `q` of the Euler–Lagrange equations of a `C²` Lagrangian `L`, an infinitesimal
symmetry `ξ` with boundary term `F` has the charge
`Q t = ∂ᵥL t (q t) (q' t) (ξ (q t)) - F t (q t)`. Its derivative is
`(d/dt ∂ᵥL) (ξ (q t)) + ∂ᵥL (Dξ (q t) (q' t)) - (∂ₜF + ∂ₓF (q' t))`: the Euler–Lagrange equations
replace `d/dt ∂ᵥL` by `∂ₓL`, and the symmetry condition at `(t, q t, q' t)` makes the derivative
`0`, so `Q` is constant on the interval `I`.

## Main statements

* `WantedExt.Physics.noether_pointSymmetry_charge`: the Noether charge of a point symmetry with a
  boundary term is constant along every solution of the Euler–Lagrange equations.

## Implementation notes

The momentum `t ↦ ∂ᵥL t (q t) (q' t)` is written through the derivative of `L` on triples
`(t, x, v)`, composed with the inclusion `v ↦ (0, 0, v)` of the last slot; that derivative is `C¹`
because `L` is `C²` on the open set `I ×ˢ U ×ˢ univ`.
-/

open Set

namespace WantedExt.Physics

/-- The derivative in the last argument is the derivative on triples, restricted to the last
slot `v ↦ (0, 0, v)`. -/
private theorem fderiv_lastArg {n : ℕ} {L : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ} {t : ℝ}
    {x v : Fin n → ℝ}
    (h : DifferentiableAt ℝ (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => L p.1 p.2.1 p.2.2)
      (t, x, v)) :
    fderiv ℝ (fun w => L t x w) v =
      (fderiv ℝ (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => L p.1 p.2.1 p.2.2) (t, x, v)).comp
        ((ContinuousLinearMap.inr ℝ ℝ _).comp (ContinuousLinearMap.inr ℝ _ _)) := by
  have hin : HasFDerivAt (fun w : Fin n → ℝ => (t, x, w))
      ((ContinuousLinearMap.inr ℝ ℝ _).comp (ContinuousLinearMap.inr ℝ _ _)) v :=
    (hasFDerivAt_prodMk_right t (x, v)).comp v (hasFDerivAt_prodMk_right x v)
  have h' := h.hasFDerivAt.comp v hin
  exact h'.fderiv

/-- Take the configuration space `ℝⁿ`, written `Fin n → ℝ`, an open interval `I ⊆ ℝ`, an open set
`U ⊆ ℝⁿ`, and a Lagrangian `L : ℝ → ℝⁿ → ℝⁿ → ℝ` of arguments `(t, x, v)` that is `C²` on
`I × U × ℝⁿ`. Write `∂ᵥL t x v` for the derivative `fderiv ℝ (fun w => L t x w) v` in `v` and
`∂ₓL t x v` for the derivative `fderiv ℝ (fun y => L t y v) x` in `x`. A solution is a `C²` curve
`q` on `I` with values in `U` that satisfies the Euler–Lagrange equations
`d/dt ∂ᵥL t (q t) (q' t) = ∂ₓL t (q t) (q' t)` at every `t ∈ I`, as equalities of linear forms,
with `q' = deriv q`. An infinitesimal symmetry with boundary term is a pair `(ξ, F)`, with
`ξ : ℝⁿ → ℝⁿ` of class `C¹` on `U` and `F : ℝ → ℝⁿ → ℝ` of class `C¹` on `I × U`, such that for all
`t ∈ I`, `x ∈ U` and `v`,
`∂ₓL t x v (ξ x) + ∂ᵥL t x v (fderiv ℝ ξ x v) =
  deriv (fun s => F s x) t + fderiv ℝ (fun y => F t y) x v`.
Then for every solution `q`, the function `Q t = ∂ᵥL t (q t) (q' t) (ξ (q t)) - F t (q t)` is
constant on `I`. When `F = 0`, a strict symmetry, the charge is `∂ᵥL t (q t) (q' t) (ξ (q t))`.

Sources: E. Noether, "Invariant variation problems", English translation by M. A. Tavel,
Transport Theory and Statistical Physics 1 (1971), 186–207, arXiv:physics/0503066v3;
V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd edition, Springer (1989),
Chapter 4. -/
public theorem noether_pointSymmetry_charge {n : ℕ}
    (I : Set ℝ) (U : Set (Fin n → ℝ)) (hI : IsOpen I ∧ I.OrdConnected ∧ I.Nonempty)
    (hU : IsOpen U) (L : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (hL : ContDiffOn ℝ 2 (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => L p.1 p.2.1 p.2.2)
      (I ×ˢ U ×ˢ univ)) (q : ℝ → Fin n → ℝ) (hq : ContDiffOn ℝ 2 q I) (hqU : ∀ t ∈ I, q t ∈ U)
    (hEL : ∀ t ∈ I,
      deriv (fun s => fderiv ℝ (fun w => L s (q s) w) (deriv q s)) t =
        fderiv ℝ (fun y => L t y (deriv q t)) (q t))
    (ξ : (Fin n → ℝ) → (Fin n → ℝ)) (hξ : ContDiffOn ℝ 1 ξ U)
    (F : ℝ → (Fin n → ℝ) → ℝ)
    (hF : ContDiffOn ℝ 1 (fun p : ℝ × (Fin n → ℝ) => F p.1 p.2) (I ×ˢ U))
    (hSymm : ∀ t ∈ I, ∀ x ∈ U, ∀ v : Fin n → ℝ,
      fderiv ℝ (fun y => L t y v) x (ξ x) + fderiv ℝ (fun w => L t x w) v (fderiv ℝ ξ x v) =
        deriv (fun s => F s x) t + fderiv ℝ (fun y => F t y) x v) :
    ∀ s ∈ I, ∀ t ∈ I,
      fderiv ℝ (fun w => L s (q s) w) (deriv q s) (ξ (q s)) - F s (q s) =
        fderiv ℝ (fun w => L t (q t) w) (deriv q t) (ξ (q t)) - F t (q t) := by
  obtain ⟨hIo, hIc, -⟩ := hI
  have hS : IsOpen (I ×ˢ U ×ˢ (univ : Set (Fin n → ℝ))) := hIo.prod (hU.prod isOpen_univ)
  have hT : IsOpen (I ×ˢ U) := hIo.prod hU
  have hLd := hL.differentiableOn (by norm_num)
  have hDL := (hL.fderiv_of_isOpen hS (m := 1) (by norm_num)).differentiableOn one_ne_zero
  have hq₁ := hq.differentiableOn (by norm_num)
  have hq₂ := (hq.deriv_of_isOpen hIo (m := 1) (by norm_num)).differentiableOn one_ne_zero
  have hξ₁ := hξ.differentiableOn one_ne_zero
  have hF₁ := hF.differentiableOn one_ne_zero
  -- The charge has derivative `0` at every point of `I`.
  have hQ : ∀ t ∈ I, HasDerivAt (fun s =>
      fderiv ℝ (fun w => L s (q s) w) (deriv q s) (ξ (q s)) - F s (q s)) 0 t := by
    intro t ht
    have hqt : DifferentiableAt ℝ q t := hq₁.differentiableAt (hIo.mem_nhds ht)
    have hq't : DifferentiableAt ℝ (deriv q) t := hq₂.differentiableAt (hIo.mem_nhds ht)
    have hxU := hqU t ht
    -- The momentum `A s = ∂ᵥL s (q s) (q' s)` is differentiable at `t`.
    have hA : DifferentiableAt ℝ
        (fun s => fderiv ℝ (fun w => L s (q s) w) (deriv q s)) t := by
      have hγ : HasDerivAt (fun s => (s, q s, deriv q s)) (1, deriv q t, deriv (deriv q) t) t :=
        (hasDerivAt_id' t).prodMk (hqt.hasDerivAt.prodMk hq't.hasDerivAt)
      have h₁ : DifferentiableAt ℝ
          (fderiv ℝ fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => L p.1 p.2.1 p.2.2)
          (t, q t, deriv q t) :=
        hDL.differentiableAt (hS.mem_nhds ⟨ht, hxU, mem_univ _⟩)
      refine ((h₁.comp t hγ.differentiableAt).clm_comp (differentiableAt_const
        ((ContinuousLinearMap.inr ℝ ℝ _).comp
          (ContinuousLinearMap.inr ℝ _ _)))).congr_of_eventuallyEq ?_
      filter_upwards [hIo.mem_nhds ht] with s hs
      exact fderiv_lastArg
        (hLd.differentiableAt (hS.mem_nhds ⟨hs, hqU s hs, mem_univ _⟩))
    have hu : HasDerivAt (fun s => ξ (q s)) (fderiv ℝ ξ (q t) (deriv q t)) t :=
      (hξ₁.differentiableAt (hU.mem_nhds hxU)).hasFDerivAt.comp_hasDerivAt t hqt.hasDerivAt
    have hFd : DifferentiableAt ℝ (fun p : ℝ × (Fin n → ℝ) => F p.1 p.2) (t, q t) :=
      hF₁.differentiableAt (hT.mem_nhds ⟨ht, hxU⟩)
    have hin : HasDerivAt (fun s => (s, q s)) (1, deriv q t) t :=
      (hasDerivAt_id' t).prodMk hqt.hasDerivAt
    have hG : HasDerivAt (fun s => F s (q s))
        (fderiv ℝ (fun p : ℝ × (Fin n → ℝ) => F p.1 p.2) (t, q t) (1, deriv q t)) t :=
      by have h' := hFd.hasFDerivAt.comp_hasDerivAt t hin; exact h'
    have hint : HasDerivAt (fun s => (s, q t)) (1, 0) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t (q t))
    have hFt' : HasDerivAt (fun s => F s (q t))
        (fderiv ℝ (fun p : ℝ × (Fin n → ℝ) => F p.1 p.2) (t, q t) (1, 0)) t :=
      by have h' := hFd.hasFDerivAt.comp_hasDerivAt t hint; exact h'
    have hinx : HasFDerivAt (fun y : Fin n → ℝ => (t, y))
        ((0 : (Fin n → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Fin n → ℝ))) (q t) :=
      (hasFDerivAt_const t (q t)).prodMk (hasFDerivAt_id (q t))
    have hFx' : HasFDerivAt (fun y => F t y)
        ((fderiv ℝ (fun p : ℝ × (Fin n → ℝ) => F p.1 p.2) (t, q t)).comp
          ((0 : (Fin n → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Fin n → ℝ)))) (q t) :=
      by have h' := hFd.hasFDerivAt.comp (q t) hinx; exact h'
    have hFt : deriv (fun s => F s (q t)) t =
        fderiv ℝ (fun p : ℝ × (Fin n → ℝ) => F p.1 p.2) (t, q t) (1, 0) :=
      hFt'.deriv
    have hFx : fderiv ℝ (fun y => F t y) (q t) (deriv q t) =
        fderiv ℝ (fun p : ℝ × (Fin n → ℝ) => F p.1 p.2) (t, q t) (0, deriv q t) := by
      rw [hFx'.fderiv]
      rfl
    have h := (hA.hasDerivAt.clm_apply hu).sub hG
    have hsplit : fderiv ℝ (fun p : ℝ × (Fin n → ℝ) => F p.1 p.2) (t, q t) (1, deriv q t) =
        fderiv ℝ (fun p : ℝ × (Fin n → ℝ) => F p.1 p.2) (t, q t) (1, 0) +
          fderiv ℝ (fun p : ℝ × (Fin n → ℝ) => F p.1 p.2) (t, q t) (0, deriv q t) := by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    rw [hsplit, ← hFt, ← hFx, hEL t ht, ← hSymm t ht (q t) hxU (deriv q t), sub_self] at h
    exact h
  intro s hs t ht
  exact hIo.is_const_of_deriv_eq_zero (f := fun s =>
      fderiv ℝ (fun w => L s (q s) w) (deriv q s) (ξ (q s)) - F s (q s)) hIc.isPreconnected
    (fun x hx => (hQ x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hQ x hx).deriv) hs ht

end WantedExt.Physics
