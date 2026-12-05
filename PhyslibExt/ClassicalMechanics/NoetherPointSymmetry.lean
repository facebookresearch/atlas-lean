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
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Noether's theorem for point symmetries of a mechanical Lagrangian

## i. Overview

For a fixed-time point symmetry, the assumed infinitesimal variation of the
Lagrangian is the total time derivative of a boundary term. Along an
Euler–Lagrange trajectory, the momentum paired with the symmetry generator,
minus that boundary term, is constant. This does not assume a global symmetry
of the action or give a converse.

## ii. Key results

- `WantedExt.Physics.noether_pointSymmetry_charge`: conservation of the corrected
  charge, with the original declaration name retained for compatibility.

## iii. References

- E. Noether, *Invariant variation problems*, translated by M. A. Tavel,
  §2, equations (11)–(13), for the divergence-identity argument.
-/

open Set

namespace WantedExt.Physics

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
  let E := Fin n → ℝ
  let phase (t : ℝ) : ℝ × E × E := (t, q t, deriv q t)
  let p (t : ℝ) : E →L[ℝ] ℝ := fderiv ℝ (fun w => L t (q t) w) (deriv q t)
  have hphase : ContDiffOn ℝ 1 phase I :=
    contDiffOn_id.prodMk ((hq.of_le (by decide)).prodMk (hq.deriv_of_isOpen hI.1 (by decide)))
  have hopen : IsOpen (I ×ˢ U ×ˢ (univ : Set E)) := hI.1.prod (hU.prod isOpen_univ)
  have hLAt (t : ℝ) (ht : t ∈ I) :
      ContDiffAt ℝ 2 (fun a : ℝ × E × E => L a.1 a.2.1 a.2.2) (phase t) :=
    hL.contDiffAt (hopen.mem_nhds ⟨ht, hqU t ht, mem_univ _⟩)
  -- The velocity derivative is the joint derivative restricted to velocity increments.
  let j : E →L[ℝ] ℝ × E × E :=
    (ContinuousLinearMap.inr ℝ ℝ (E × E)).comp (ContinuousLinearMap.inr ℝ E E)
  have hp : ContDiffOn ℝ 1 p I := by
    have hjoint : ContDiffOn ℝ 1
        (fun t => fderiv ℝ (fun a : ℝ × E × E => L a.1 a.2.1 a.2.2) (phase t)) I := by
      intro t ht
      exact ((hLAt t ht).fderiv_right (by decide)).comp_contDiffWithinAt t (hphase t ht)
    refine (hjoint.clm_comp (contDiffOn_const (c := j))).congr ?_
    intro t ht
    have hinj : HasFDerivAt (fun w : E => (t, q t, w)) j (deriv q t) :=
      (hasFDerivAt_prodMk_right t (q t, deriv q t)).comp (deriv q t)
        (hasFDerivAt_prodMk_right (q t) (deriv q t))
    exact (((hLAt t ht).differentiableAt (by decide)).hasFDerivAt.comp (deriv q t) hinj).fderiv
  let charge (t : ℝ) := p t (ξ (q t)) - F t (q t)
  have hcharge (t : ℝ) (ht : t ∈ I) : HasDerivAt charge 0 t := by
    have hq' : HasDerivAt q (deriv q t) t :=
      ((hq.contDiffAt (hI.1.mem_nhds ht)).differentiableAt (by decide)).hasDerivAt
    have hξ' := (hξ.contDiffAt (hU.mem_nhds (hqU t ht))).differentiableAt_one.hasFDerivAt
    have hξq := hξ'.comp_hasDerivAt t hq'
    have hp' := (hp.contDiffAt (hI.1.mem_nhds ht)).differentiableAt_one.hasDerivAt
    have hprod := hp'.clm_apply hξq
    -- The time and configuration partials of F come from a single joint derivative.
    let dF := fderiv ℝ (fun a : ℝ × E => F a.1 a.2) (t, q t)
    have hF' : HasFDerivAt (fun a : ℝ × E => F a.1 a.2) dF (t, q t) :=
      (hF.contDiffAt ((hI.1.prod hU).mem_nhds ⟨ht, hqU t ht⟩)).differentiableAt_one.hasFDerivAt
    have htime := hF'.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (q t)))
    change HasDerivAt (fun s => F s (q t)) (dF (1, 0)) t at htime
    have hspace : HasFDerivAt (fun y => F t y) (dF.comp (ContinuousLinearMap.inr ℝ ℝ E)) (q t) :=
      hF'.comp (q t) (hasFDerivAt_prodMk_right t (q t))
    have hsum : dF (1, deriv q t) =
        deriv (fun s => F s (q t)) t + fderiv ℝ (fun y => F t y) (q t) (deriv q t) := by
      rw [htime.deriv, hspace.fderiv]
      change dF (1, deriv q t) = dF (1, 0) + dF (0, deriv q t)
      rw [← map_add, Prod.mk_add_mk, zero_add, add_zero]
    have hFq := hF'.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hq')
    have h := hprod.sub hFq
    change HasDerivAt charge
      (deriv p t (ξ (q t)) + p t (fderiv ℝ ξ (q t) (deriv q t)) - dF (1, deriv q t)) t at h
    rw [show deriv p t = _ from hEL t ht, hSymm t ht (q t) (hqU t ht) (deriv q t),
      hsum, sub_self] at h
    exact h
  exact fun s hs t ht => hI.1.is_const_of_deriv_eq_zero
    hI.2.1.convex.isPreconnected
    (fun x hx => (hcharge x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hcharge x hx).deriv) hs ht

end WantedExt.Physics
