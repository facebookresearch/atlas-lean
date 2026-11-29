/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/
module

public import MathlibExt.LinearAlgebra.LinearPMap.NaturalComposition
public import MathlibExt.LinearAlgebra.SemilinearPMap.NaturalComposition
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.NormNum

/-!
# Proper-domain natural composites over complex and natural-number scalars

The complex inner map conjugates the first coordinate and multiplies by 1+I;
the outer map multiplies it by I. Their common proper domain is the first
coordinate axis. The natural-number example uses genuine semimodules without
additive groups and multiplies a positive input by two and then three.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NaturalCompScalarSemiringSmoke

private abbrev C := ℂ × ℂ
private abbrev sigma := starRingEnd ℂ
private def CDomain : Submodule ℂ C := LinearMap.ker (LinearMap.snd ℂ ℂ ℂ)

private def complexInner : C →ₛₗ.[sigma] C where
  domain := CDomain
  toFun :=
    { toFun := fun x => ((1 + Complex.I) * sigma (x : C).1, 0)
      map_add' := by
        intro x y
        apply Prod.ext
        · simp [map_add, mul_add]
        · simp
      map_smul' := by
        intro c x
        apply Prod.ext
        · simp [smul_eq_mul, map_mul, mul_left_comm]
        · simp }

private def complexOuter : C →ₗ.[ℂ] C where
  domain := CDomain
  toFun :=
    { toFun := fun x => (Complex.I * (x : C).1, 0)
      map_add' := by
        intro x y
        apply Prod.ext
        · simp [mul_add]
        · simp
      map_smul' := by
        intro c x
        apply Prod.ext
        · simp [smul_eq_mul, mul_left_comm]
        · simp }

private def complexComposite :=
  LinearPMap.naturalComp (rho := sigma) complexOuter complexInner

private theorem complex_mem (x : C) :
    x ∈ complexComposite.domain ↔ x ∈ CDomain := by
  rw [complexComposite, LinearPMap.mem_domain_naturalComp (rho := sigma)]
  constructor
  · rintro ⟨hx, _⟩
    exact hx
  · intro hx
    refine ⟨hx, ?_⟩
    change (0 : ℂ) = 0
    rfl

example : complexComposite.domain = CDomain ∧ CDomain ≠ ⊤ := by
  constructor
  · apply Submodule.ext
    intro x
    exact complex_mem x
  · intro h
    have hx : ((0, 1) : C) ∈ CDomain := by
      rw [h]
      exact Submodule.mem_top
    change (1 : ℂ) = 0 at hx
    exact one_ne_zero hx

example :
    ∃ hx : ((1 + Complex.I, 0) : C) ∈ complexComposite.domain,
      complexComposite ⟨(1 + Complex.I, 0), hx⟩ = (2 * Complex.I, 0) := by
  have hD : ((1 + Complex.I, 0) : C) ∈ CDomain := rfl
  have hx := (complex_mem ((1 + Complex.I, 0) : C)).2 hD
  refine ⟨hx, ?_⟩
  have hi : complexInner ⟨(1 + Complex.I, 0), hD⟩ ∈ complexOuter.domain := rfl
  unfold complexComposite
  rw [LinearPMap.naturalComp_apply (rho := sigma) complexOuter complexInner
      (1 + Complex.I, 0) hx hD hi]
  change (Complex.I * ((1 + Complex.I) * sigma (1 + Complex.I)), (0 : ℂ)) =
    (2 * Complex.I, 0)
  apply Prod.ext <;>
    norm_num [sigma, Complex.ext_iff, Complex.mul_re, Complex.mul_im]

private abbrev N := ℕ × ℕ
private def NDomain : Submodule ℕ N := LinearMap.ker (LinearMap.snd ℕ ℕ ℕ)

private def scaleN (k : ℕ) : SemilinearPMap (RingHom.id ℕ) N N where
  domain := NDomain
  toFun :=
    { toFun := fun x => (k * (x : N).1, 0)
      map_add' := by
        intro x y
        apply Prod.ext
        · simp [mul_add]
        · simp
      map_smul' := by
        intro c x
        apply Prod.ext
        · simp [smul_eq_mul, mul_left_comm]
        · simp }

private def naturalComposite : SemilinearPMap (RingHom.id ℕ) N N :=
  SemilinearPMap.naturalComp (rho := RingHom.id ℕ) (scaleN 3) (scaleN 2)

private theorem natural_mem (x : N) :
    x ∈ naturalComposite.domain ↔ x ∈ NDomain := by
  rw [naturalComposite, SemilinearPMap.mem_domain_naturalComp (rho := RingHom.id ℕ)]
  constructor
  · rintro ⟨hx, _⟩
    exact hx
  · intro hx
    refine ⟨hx, ?_⟩
    change (0 : ℕ) = 0
    rfl

example : naturalComposite.domain = NDomain ∧ NDomain ≠ ⊤ := by
  constructor
  · apply Submodule.ext
    intro x
    exact natural_mem x
  · intro h
    have hx : ((0, 1) : N) ∈ NDomain := by
      rw [h]
      exact Submodule.mem_top
    change (1 : ℕ) = 0 at hx
    exact one_ne_zero hx

example :
    ∃ hx : ((5, 0) : N) ∈ naturalComposite.domain,
      naturalComposite ⟨(5, 0), hx⟩ = (30, 0) := by
  have hD : ((5, 0) : N) ∈ NDomain := rfl
  have hx := (natural_mem ((5, 0) : N)).2 hD
  refine ⟨hx, ?_⟩
  have hi : scaleN 2 ⟨(5, 0), hD⟩ ∈ (scaleN 3).domain := rfl
  unfold naturalComposite
  rw [SemilinearPMap.naturalComp_apply (rho := RingHom.id ℕ)
      (scaleN 3) (scaleN 2) (5, 0) hx hD hi]
  change ((3 * (2 * 5), 0) : ℕ × ℕ) = (30, 0)
  norm_num

end NaturalCompScalarSemiringSmoke
