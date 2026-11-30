/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Basic
import Mathlib.Tactic

/-!
# Continuous `1`-cocycles

Let `X` be a topological representation of a topological group `G`. Mathlib's continuous
cohomology `continuousCohomology n X` is the cohomology of the complex of homogeneous cochains,
which in degree `1` are the `G`-invariant `σ ∈ C(G, C(G, X))`, so that
`σ (g * x) (g * y) = g • σ x y`. This file compares the degree-`1` homogeneous cocycles with the
usual continuous inhomogeneous `1`-cocycles.

* `ContinuousCohomology.oneCocycles X`: the continuous maps `f : G → X` with
  `f (g * h) = f g + g • f h`.
* `ContinuousCohomology.oneCoboundaries X`: the continuous maps `g ↦ g • m - m`.
* `ContinuousCohomology.oneCocyclesMap X`: the `k`-linear map from the kernel of the differential
  on homogeneous `1`-cochains to `oneCocycles X`, `σ ↦ (g ↦ σ 1 g)`.
* `ContinuousCohomology.oneCocyclesEquiv X h`: this map is an isomorphism when the action
  `G × X → X` is jointly continuous; its inverse is `f ↦ (x ↦ (y ↦ x • f (x⁻¹ * y)))`.
* `ContinuousCohomology.oneCocyclesMap_mem_oneCoboundaries_iff`: a homogeneous `1`-cocycle is a
  coboundary of a homogeneous `0`-cochain exactly when its inhomogeneous form is in
  `oneCoboundaries X`.

With Mathlib's differential, a homogeneous `1`-cochain `σ` has
`(d σ) x y z = σ y z - σ x z + σ x y`; at `(1, g, g * h)` this is `g • f h - f (g * h) + f g` for
`f = σ 1`, the inhomogeneous cocycle condition.
-/

@[expose] public section

namespace ContinuousCohomology

open CategoryTheory TopRep ContRepresentation

variable {k G : Type*} [Ring k] [Group G] [TopologicalSpace k] [TopologicalSpace G]
  [IsTopologicalGroup G]
variable (X : TopRep k G)

/-- The continuous inhomogeneous `1`-cocycles of a topological representation `X`: the continuous
maps `f : G → X` with `f (g * h) = f g + g • f h`. -/
def oneCocycles : Submodule k C(G, X) where
  carrier := {f | ∀ g h : G, f (g * h) = f g + X.ρ g (f h)}
  add_mem' {f f'} hf hf' g h := by
    simp only [Set.mem_ofPred_eq] at hf hf'
    simp only [ContinuousMap.add_apply, hf g h, hf' g h, map_add]
    abel
  zero_mem' g h := by simp
  smul_mem' c f hf g h := by
    simp only [Set.mem_ofPred_eq] at hf
    simp only [ContinuousMap.smul_apply, hf g h, smul_add, map_smul]

/-- The continuous inhomogeneous `1`-coboundaries of a topological representation `X`: the
continuous maps of the form `g ↦ g • m - m`. -/
def oneCoboundaries : Submodule k C(G, X) where
  carrier := {f | ∃ m : X, ∀ g : G, f g = X.ρ g m - m}
  add_mem' {f f'} := by
    rintro ⟨m, hm⟩ ⟨m', hm'⟩
    exact ⟨m + m', fun g => by simp only [ContinuousMap.add_apply, hm g, hm' g, map_add]; abel⟩
  zero_mem' := ⟨0, fun g => by simp⟩
  smul_mem' c f := by
    rintro ⟨m, hm⟩
    exact ⟨c • m, fun g => by simp only [ContinuousMap.smul_apply, hm g, map_smul, smul_sub]⟩

omit [IsTopologicalGroup G] in
lemma mem_oneCocycles_iff (f : C(G, X)) :
    f ∈ oneCocycles X ↔ ∀ g h : G, f (g * h) = f g + X.ρ g (f h) := Iff.rfl

omit [IsTopologicalGroup G] in
lemma mem_oneCoboundaries_iff (f : C(G, X)) :
    f ∈ oneCoboundaries X ↔ ∃ m : X, ∀ g : G, f g = X.ρ g m - m := Iff.rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] in
-- The action of a product is the composite of the actions.
lemma ρ_apply_ρ_apply (g h : G) (v : X) : X.ρ g (X.ρ h v) = X.ρ (g * h) v := by
  simp [map_mul]

omit [IsTopologicalGroup G] in
lemma oneCoboundaries_le_oneCocycles : oneCoboundaries X ≤ oneCocycles X := by
  rintro f ⟨m, hm⟩ g h
  simp only [hm, map_sub, ρ_apply_ρ_apply]
  abel

-- The differential on homogeneous `0`-cochains, pointwise.
lemma d_one_apply (τ : C(G, X)) (x y : G) : (((d X 1).hom τ) x y : X) = τ y - τ x := by
  simp [d_succ, hom_sub, ContIntertwiningMap.sub_apply, d_zero]

-- The differential on homogeneous `1`-cochains, pointwise.
lemma d_two_apply (F : C(G, C(G, X))) (x y z : G) :
    (((d X 2).hom F) x y z : X) = F y z - F x z + F x y := by
  simp [d_succ, hom_sub, ContIntertwiningMap.sub_apply, d_zero]
  abel

-- A homogeneous `0`-cochain is determined by its value at `1`.
lemma homogeneous_zero_apply (τ : (homogeneousCochains X).X 0) (x : G) :
    (τ.1 x : X) = X.ρ x (τ.1 1) := by
  have h := DFunLike.congr_fun ((mem_invariants τ.1).1 τ.2 x) x
  simpa using h.symm

-- A homogeneous `1`-cochain is determined by its restriction to `1`.
lemma homogeneous_one_apply (σ : (homogeneousCochains X).X 1) (x y : G) :
    (σ.1 x y : X) = X.ρ x (σ.1 1 (x⁻¹ * y)) := by
  have h := DFunLike.congr_fun (DFunLike.congr_fun ((mem_invariants σ.1).1 σ.2 x) x) y
  simpa using h.symm

lemma mem_ker_d_one_iff (σ : (homogeneousCochains X).X 1) :
    σ ∈ ((homogeneousCochains X).d 1 2).hom.ker ↔
      ∀ x y z : G, (σ.1 y z : X) - σ.1 x z + σ.1 x y = 0 := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Subtype.ext_iff,
    homogeneousCochains.d_apply]
  constructor
  · intro h x y z
    have := DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun h x) y) z
    rw [d_two_apply] at this
    simpa using this
  · intro h
    ext x y z
    rw [d_two_apply, h]
    rfl

lemma oneCocyclesMap_mem (σ : ((homogeneousCochains X).d 1 2).hom.ker) :
    σ.1.1 1 ∈ oneCocycles X := by
  intro g h
  have hσ := (mem_ker_d_one_iff X σ.1).1 σ.2 1 g (g * h)
  rw [homogeneous_one_apply X σ.1 g (g * h), inv_mul_cancel_left] at hσ
  have h2 : (σ.1.1 1 (g * h) : X) = σ.1.1 1 g + X.ρ g (σ.1.1 1 h) := by
    rw [← sub_eq_zero, ← neg_eq_zero, ← hσ]
    abel
  exact h2

/-- The inhomogeneous form `g ↦ σ 1 g` of a homogeneous `1`-cocycle `σ`. -/
def oneCocyclesMap : ((homogeneousCochains X).d 1 2).hom.ker →ₗ[k] oneCocycles X where
  toFun σ := ⟨σ.1.1 1, oneCocyclesMap_mem X σ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma oneCocyclesMap_apply (σ : ((homogeneousCochains X).d 1 2).hom.ker) (g : G) :
    ((oneCocyclesMap X σ : oneCocycles X) : C(G, X)) g = σ.1.1 1 g := rfl

variable {X} (h : Continuous fun p : G × X ↦ X.ρ p.1 p.2)
include h

/-- The homogeneous `1`-cochain `x ↦ (y ↦ x • f (x⁻¹ * y))` of a continuous map `f : G → X`, for a
jointly continuous action. -/
def homogeneousOfOneCochain (f : C(G, X)) : C(G, C(G, X)) :=
  ContinuousMap.curry ⟨fun p : G × G ↦ X.ρ p.1 (f (p.1⁻¹ * p.2)),
    h.comp (continuous_fst.prodMk (f.continuous.comp
      ((continuous_fst.inv).mul continuous_snd)))⟩

-- The homogeneous `1`-cochain of `f`, pointwise.
lemma homogeneousOfOneCochain_apply (f : C(G, X)) (x y : G) :
    (homogeneousOfOneCochain h f x y : X) = X.ρ x (f (x⁻¹ * y)) := rfl

-- The homogeneous `1`-cochain of `f` is `G`-invariant.
lemma homogeneousOfOneCochain_mem (f : C(G, X)) :
    homogeneousOfOneCochain h f ∈ ((resolution' X).X 1).ρ.invariants := by
  rw [mem_invariants]
  intro g
  ext x y
  rw [coind₁_apply_apply, coind₁_apply_apply, homogeneousOfOneCochain_apply,
    homogeneousOfOneCochain_apply, ρ_apply_ρ_apply, mul_inv_cancel_left,
    show (g⁻¹ * x)⁻¹ * (g⁻¹ * y) = x⁻¹ * y by group]

-- The homogeneous `1`-cochain of a `1`-cocycle is a homogeneous `1`-cocycle.
lemma homogeneousOfOneCochain_mem_ker (f : oneCocycles X) :
    (⟨homogeneousOfOneCochain h f, homogeneousOfOneCochain_mem h f⟩ :
      (homogeneousCochains X).X 1) ∈ ((homogeneousCochains X).d 1 2).hom.ker := by
  rw [mem_ker_d_one_iff]
  intro x y z
  simp only [homogeneousOfOneCochain_apply]
  have hf := f.2 (x⁻¹ * y) (y⁻¹ * z)
  rw [show x⁻¹ * y * (y⁻¹ * z) = x⁻¹ * z by group] at hf
  rw [hf, map_add, ρ_apply_ρ_apply, mul_inv_cancel_left]
  abel

/-- **Homogeneous and inhomogeneous continuous `1`-cocycles.** If the action of `G` on `X` is
jointly continuous, then `σ ↦ (g ↦ σ 1 g)` is a `k`-linear isomorphism from the homogeneous
continuous `1`-cocycles of `X` (the kernel of the differential of Mathlib's complex of homogeneous
cochains in degree `1`) to the continuous inhomogeneous `1`-cocycles `oneCocycles X`. The inverse
sends `f` to `x ↦ (y ↦ x • f (x⁻¹ * y))`. -/
def oneCocyclesEquiv : ((homogeneousCochains X).d 1 2).hom.ker ≃ₗ[k] oneCocycles X where
  __ := oneCocyclesMap X
  invFun f := ⟨⟨homogeneousOfOneCochain h f, homogeneousOfOneCochain_mem h f⟩,
    homogeneousOfOneCochain_mem_ker h f⟩
  left_inv σ := by
    apply Subtype.ext
    apply Subtype.ext
    ext x y
    exact (homogeneous_one_apply X σ.1 x y).symm
  right_inv f := by
    apply Subtype.ext
    ext g
    change X.ρ 1 (f.1 (1⁻¹ * g)) = f.1 g
    simp

@[simp]
lemma oneCocyclesEquiv_apply (σ : ((homogeneousCochains X).d 1 2).hom.ker) :
    oneCocyclesEquiv h σ = oneCocyclesMap X σ := rfl

omit h in
/-- **Coboundaries in degree one.** A homogeneous continuous `1`-cocycle `σ` is the differential of
a homogeneous `0`-cochain exactly when its inhomogeneous form `g ↦ σ 1 g` has the form
`g ↦ g • m - m`. -/
theorem oneCocyclesMap_mem_oneCoboundaries_iff (σ : ((homogeneousCochains X).d 1 2).hom.ker) :
    ((oneCocyclesMap X σ : oneCocycles X) : C(G, X)) ∈ oneCoboundaries X ↔
      σ.1 ∈ ((homogeneousCochains X).d 0 1).hom.range := by
  constructor
  · rintro ⟨m, hm⟩
    -- the homogeneous `0`-cochain `g ↦ g • m`
    let τ : C(G, X) := σ.1.1 1 + ContinuousMap.const G m
    have hτ : ∀ g, (τ g : X) = X.ρ g m := fun g => by
      simp only [τ, ContinuousMap.add_apply, ContinuousMap.const_apply]
      rw [← oneCocyclesMap_apply, hm g, sub_add_cancel]
    have hτmem : τ ∈ ((resolution' X).X 0).ρ.invariants := by
      rw [mem_invariants]
      intro g
      ext x
      simp only [coind₁_apply_apply, hτ, ρ_apply_ρ_apply, mul_inv_cancel_left]
    refine ⟨⟨τ, hτmem⟩, ?_⟩
    apply Subtype.ext
    rw [ContinuousLinearMap.coe_coe, homogeneousCochains.d_apply]
    ext x y
    rw [d_one_apply, hτ, hτ, homogeneous_one_apply X σ.1 x y, ← oneCocyclesMap_apply,
      hm, map_sub, ρ_apply_ρ_apply, mul_inv_cancel_left]
  · rintro ⟨τ, hτ⟩
    refine ⟨τ.1 1, fun g => ?_⟩
    have h1 := congrArg (fun s : (homogeneousCochains X).X 1 => (s.1 1 g : X)) hτ
    simp only [ContinuousLinearMap.coe_coe] at h1
    rw [homogeneousCochains.d_apply, d_one_apply] at h1
    rw [oneCocyclesMap_apply, ← h1, homogeneous_zero_apply X τ g]

end ContinuousCohomology
