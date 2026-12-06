/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import
  MathlibExt.AlgebraicTopology.CosimplicialObject.PairwiseNeighbourFirstOrderRebaseKernel

/-!
# Fiber coordinates on the first-order rebase kernel

Choose a representative in each vertex fiber, with vertex zero representing its own
fiber. The kernel has one free generator in each direction for each nonrepresentative
vertex: its displacement minus that of its representative. The coefficient of this
generator is the original displacement coefficient at the nonrepresentative vertex.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace PairwiseNeighbour

universe u v

variable {K L : SimplexCategory}

/-- Displacement blocks whose vertices are not the chosen representatives of their fibers.
The choice on target vertices outside the image of `θ` is immaterial. -/
abbrev NonrepresentativeBlock (θ : K ⟶ L) (rep : Fin (L.len + 1) → Fin (K.len + 1)) :=
  {b : Fin K.len // rep (θ.toOrderHom b.succ) ≠ b.succ}

variable (R : Type u) [CommRing R] (ι : Type v) (θ : K ⟶ L)
  (rep : Fin (L.len + 1) → Fin (K.len + 1))

local notation "D" => (Fin K.len × ι) →₀ R
local notation "C" => (NonrepresentativeBlock θ rep × ι) →₀ R

/-- Combine the differences between nonrepresentative vertex displacements and their
fiber representatives, with the chosen coefficients. -/
def fiberKernelCombination : C →ₗ[R] D :=
  Finsupp.linearCombination R fun p ↦
    displacementVector R ι K p.1.val.succ p.2 -
      displacementVector R ι K (rep (θ.toOrderHom p.1.val.succ)) p.2

/-- The linear restriction to coefficients at nonrepresentative vertices. -/
def fiberKernelCoefficients : D →ₗ[R] C :=
  Finsupp.lcomapDomain (fun p ↦ (p.1.val, p.2)) (by
    rintro ⟨a, i⟩ ⟨b, j⟩ h
    have hb : a.val = b.val := congrArg Prod.fst h
    have hi : i = j := congrArg (fun p : Fin K.len × ι ↦ p.2) h
    exact Prod.ext (Subtype.ext hb) hi)

/-- Restricting to a nonrepresentative block retains its original coefficient. -/
@[simp]
theorem fiberKernelCoefficients_apply (x : D) (b : NonrepresentativeBlock θ rep) (i : ι) :
    fiberKernelCoefficients R ι θ rep x (b, i) = x (b.val, i) := rfl

variable (hrep : ∀ v, θ.toOrderHom (rep (θ.toOrderHom v)) = θ.toOrderHom v)
  (hzero : rep (θ.toOrderHom 0) = 0)

include hrep hzero in
private theorem combination_range :
    LinearMap.range (fiberKernelCombination R ι θ rep) = LinearMap.ker (rebaseLinear R ι θ) := by
  rw [ker_rebaseLinear_eq_span_fiberDifferences_of_hom, fiberKernelCombination,
    Finsupp.range_linearCombination]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨b, i⟩, rfl⟩
    exact Submodule.subset_span ⟨b.val.succ, rep (θ.toOrderHom b.val.succ), i,
      (hrep b.val.succ).symm, rfl⟩
  · let g := fun p : NonrepresentativeBlock θ rep × ι ↦
      displacementVector R ι K p.1.val.succ p.2 -
        displacementVector R ι K (rep (θ.toOrderHom p.1.val.succ)) p.2
    have diff_mem (v : Fin (K.len + 1)) (i : ι) :
        displacementVector R ι K v i - displacementVector R ι K (rep (θ.toOrderHom v)) i ∈
          Submodule.span R (Set.range g) := by
      rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨b, rfl⟩
      · rw [hzero, sub_self]
        exact Submodule.zero_mem _
      · by_cases h : rep (θ.toOrderHom b.succ) = b.succ
        · rw [h, sub_self]
          exact Submodule.zero_mem _
        · exact Submodule.subset_span ⟨(⟨b, h⟩, i), rfl⟩
    apply Submodule.span_le.mpr
    rintro _ ⟨v, w, i, h, rfl⟩
    have hv := diff_mem v i
    have hw := diff_mem w i
    rw [← h] at hw
    change displacementVector R ι K v i - displacementVector R ι K w i ∈
      Submodule.span R (Set.range g)
    simpa only [sub_sub_sub_cancel_right] using (Submodule.span R (Set.range g)).sub_mem hv hw

include hrep in
private theorem coefficients_representative (v : Fin (K.len + 1)) (i : ι) :
    fiberKernelCoefficients R ι θ rep
      (displacementVector R ι K (rep (θ.toOrderHom v)) i) = 0 := by
  have hfix : rep (θ.toOrderHom (rep (θ.toOrderHom v))) = rep (θ.toOrderHom v) :=
    congrArg rep (hrep v)
  rcases Fin.eq_zero_or_eq_succ (rep (θ.toOrderHom v)) with h | ⟨a, h⟩
  · rw [h, displacementVector_zero, map_zero]
  · rw [h] at hfix
    rw [h, displacementVector_succ]
    ext ⟨b, j⟩
    rw [fiberKernelCoefficients_apply]
    have hne : (a, i) ≠ (b.val, j) := by
      intro hp
      have he : a = b.val := congrArg Prod.fst hp
      subst a
      exact b.property hfix
    exact Finsupp.single_eq_of_ne' hne

include hrep in
private theorem coefficients_comp_combination :
    (fiberKernelCoefficients R ι θ rep).comp (fiberKernelCombination R ι θ rep) = LinearMap.id := by
  apply Finsupp.lhom_ext
  rintro ⟨b, i⟩ a
  have hsingle : fiberKernelCoefficients R ι θ rep (displacementVector R ι K b.val.succ i) =
      Finsupp.single (b, i) 1 := by
    rw [displacementVector_succ]
    exact Finsupp.comapDomain_single _ (b, i) 1 _
  rw [LinearMap.comp_apply, fiberKernelCombination, Finsupp.linearCombination_single,
    map_smul, map_sub, hsingle, coefficients_representative R ι θ rep hrep, sub_zero,
    Finsupp.smul_single, smul_eq_mul, mul_one, LinearMap.id_apply]

/-- The kernel of the actual rebase is the free module on nonrepresentative vertices in
each direction, with generator the difference from the chosen fiber representative. -/
def fiberKernelEquiv : C ≃ₗ[R] LinearMap.ker (rebaseLinear R ι θ) where
  toFun x := ⟨fiberKernelCombination R ι θ rep x, by
    rw [← combination_range R ι θ rep hrep hzero]
    exact ⟨x, rfl⟩⟩
  invFun x := fiberKernelCoefficients R ι θ rep x.val
  left_inv x := by
    exact LinearMap.congr_fun (coefficients_comp_combination R ι θ rep hrep) x
  right_inv x := by
    have hx : x.val ∈ LinearMap.range (fiberKernelCombination R ι θ rep) := by
      rw [combination_range R ι θ rep hrep hzero]
      exact x.property
    obtain ⟨z, hz⟩ := hx
    apply Subtype.ext
    change fiberKernelCombination R ι θ rep (fiberKernelCoefficients R ι θ rep x.val) = x.val
    rw [← hz]
    exact congrArg (fiberKernelCombination R ι θ rep)
      (LinearMap.congr_fun (coefficients_comp_combination R ι θ rep hrep) z)
  map_add' x y := Subtype.ext (map_add (fiberKernelCombination R ι θ rep) x y)
  map_smul' a x := Subtype.ext (map_smul (fiberKernelCombination R ι θ rep) a x)

/-- A coefficient on one basis generator multiplies the actual displacement difference. -/
@[simp]
theorem fiberKernelEquiv_single (b : NonrepresentativeBlock θ rep) (i : ι) (a : R) :
    (fiberKernelEquiv R ι θ rep hrep hzero (Finsupp.single (b, i) a)).val =
      a • (displacementVector R ι K b.val.succ i -
        displacementVector R ι K (rep (θ.toOrderHom b.val.succ)) i) :=
  Finsupp.linearCombination_single R a (b, i)

/-- The inverse basis coordinates are read directly at the nonrepresentative vertices. -/
@[simp]
theorem fiberKernelEquiv_symm_apply (x : LinearMap.ker (rebaseLinear R ι θ))
    (b : NonrepresentativeBlock θ rep) (i : ι) :
    (fiberKernelEquiv R ι θ rep hrep hzero).symm x (b, i) = x.val (b.val, i) := rfl

end PairwiseNeighbour
