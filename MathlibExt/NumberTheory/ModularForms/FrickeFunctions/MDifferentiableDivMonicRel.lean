/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_WLight_exists_mdifferentiable_div_of_monicRel.lean`
and
`P2M/Sol/S_WLight_exists_mdifferentiable_div_of_monicRel.lean`
(https://github.com/anthropics/fermats-last-theorem):
Compared with the source files at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`.
Copyright 2026 Anthropic, PBC
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits:
Mathlib — https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
The source is machine-generated proof code built around a proof-extraction
framework; the statements and proofs are reused here with that machinery
removed and the names restated in Mathlib style.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import MathlibExt.NumberTheory.ModularForms.FrickeFunctions.AnalyticDivMonicRel

/-!
# Holomorphic quotients on the upper half-plane from monic relations

This file transfers the analytic quotient criterion to holomorphic functions on the upper
half-plane.

## Main statement

* `UpperHalfPlane.exists_mdifferentiable_div_of_monicRel`
-/
namespace FrickeFunctions.MDifferentiableDivMonicRel

noncomputable section

open Complex
open Real
open UpperHalfPlane
open Polynomial
open Real.Polynomial
open scoped Topology Manifold MatrixGroups

namespace Aux
open Aux

section HBridge

private lemma analyticOnNhd_comp_ofComplex {f : ℍ → ℂ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) :
    AnalyticOnNhd ℂ (f ∘ ofComplex) upperHalfPlaneSet :=
  (UpperHalfPlane.mdifferentiable_iff.mp hf).analyticOnNhd isOpen_upperHalfPlaneSet

private lemma mdifferentiable_of_analyticOnNhd {f : ℍ → ℂ}
    (hf : AnalyticOnNhd ℂ (f ∘ ofComplex) upperHalfPlaneSet) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f :=
  UpperHalfPlane.mdifferentiable_iff.mpr hf.differentiableOn

private theorem mdifferentiable_eq_zero_or_eq_zero_of_mul_eq_zero {f g : ℍ → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g)
    (hfg : f * g = 0) : f = 0 ∨ g = 0 := by
  rw [UpperHalfPlane.mdifferentiable_iff] at hf hg
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_upperHalfPlaneSet
  have key := AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (hf.analyticOnNhd hU)
    (hg.analyticOnNhd hU) (fun z hz ↦ by
      have := congrFun hfg (ofComplex z)
      simpa using this) (convex_halfSpace_im_gt 0).isPreconnected
  rcases key with k | k
  · left; funext τ; simpa [ofComplex_apply] using k (τ : ℂ) τ.im_pos
  · right; funext τ; simpa [ofComplex_apply] using k (τ : ℂ) τ.im_pos

end HBridge

end Aux

open _root_.FrickeFunctions.MDifferentiableDivMonicRel.Aux in
/-- Let `a`, `b` and `c k` (`k < d`) be holomorphic on the upper half-plane with `b ≠ 0`. If `a ^ d
+ ∑_{k < d} c k b ^ (d - k) a ^ k = 0`, then `a = F b` for a holomorphic `F`. -/
public theorem _root_.UpperHalfPlane.exists_mdifferentiable_div_of_monicRel {a b : ℍ → ℂ} {c : ℕ →
    ℍ → ℂ} {d : ℕ}
    (hahol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) a) (hbhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) b)
    (hb0 : b ≠ 0) (hc : ∀ k < d, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (c k))
    (hrel : a ^ d + ∑ k ∈ Finset.range d, c k * b ^ (d - k) * a ^ k = 0) :
    ∃ F : ℍ → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F ∧ F * b = a := by
  obtain ⟨τ₀, hτ₀⟩ := Function.ne_iff.mp hb0
  have hrelH : ∀ τ : ℍ, a τ ^ d
      + ∑ k ∈ Finset.range d, c k τ * b τ ^ (d - k) * a τ ^ k = 0 := by
    intro τ
    simpa only [Pi.add_apply, Pi.pow_apply, Finset.sum_apply, Pi.mul_apply,
      Pi.zero_apply] using congrFun hrel τ
  let a' := a ∘ ofComplex
  let b' := b ∘ ofComplex
  let c' := fun k ↦ (c k) ∘ ofComplex
  have hrel' : Set.EqOn (a' ^ d + ∑ k ∈ Finset.range d, c' k * b' ^ (d - k) * a' ^ k) 0
      upperHalfPlaneSet := by
    intro z hz
    simp only [Pi.add_apply, Pi.pow_apply, Finset.sum_apply, Pi.mul_apply, Pi.zero_apply,
      a', b', c', comp_ofComplex_of_im_pos _ z hz]
    exact hrelH ⟨z, hz⟩
  obtain ⟨H', hH'an, hH'eq⟩ := AnalyticOnNhd.exists_div_of_monicRel isOpen_upperHalfPlaneSet
    (convex_halfSpace_im_gt 0).isPreconnected (analyticOnNhd_comp_ofComplex hahol)
    (analyticOnNhd_comp_ofComplex hbhol)
    ⟨(τ₀ : ℂ), τ₀.im_pos, by
      simpa [b', comp_ofComplex_of_im_pos b _ τ₀.im_pos] using hτ₀⟩
    (fun k hk ↦ analyticOnNhd_comp_ofComplex (hc k hk)) hrel'
  have hHmem : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ : ℍ ↦ H' ↑τ) := by
    apply mdifferentiable_of_analyticOnNhd
    refine AnalyticOnNhd.congr isOpen_upperHalfPlaneSet hH'an (fun z hz ↦ ?_)
    exact (comp_ofComplex_of_im_pos (fun τ : ℍ ↦ H' ↑τ) z hz).symm
  refine ⟨fun τ ↦ H' ↑τ, hHmem, ?_⟩
  funext τ
  have heq := hH'eq τ.im_pos
  simp only [Pi.mul_apply, Function.comp_apply, ofComplex_apply] at heq
  change H' ↑τ * b τ = a τ
  rw [mul_comm]
  exact heq.symm

end

end MDifferentiableDivMonicRel

end FrickeFunctions
