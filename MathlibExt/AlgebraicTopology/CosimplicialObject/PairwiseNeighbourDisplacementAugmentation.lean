/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.CosimplicialObject.PairwiseNeighbourFirstOrderRebase

/-!
# First-order displacements as an augmentation kernel

A displacement with label `i` at vertex `v` corresponds to the signed vertex vector
`[v, i] − [0, i]`. Its total coefficient in each direction is zero. Conversely,
forgetting the coefficients at vertex zero recovers the displacement. In these
coordinates rebasing is the restriction of the ordinary pushforward of vertex vectors.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped BigOperators

namespace PairwiseNeighbour

universe u v

variable (R : Type u) [CommRing R] (ι : Type v) (K : SimplexCategory)

local notation "D" => (Fin K.len × ι) →₀ R
local notation "V" => (Fin (K.len + 1) × ι) →₀ R

/-- Sum vertex coefficients with the same direction label. -/
def vertexAugmentation : V →ₗ[R] (ι →₀ R) :=
  Finsupp.lmapDomain R R Prod.snd

/-- The coefficient of a direction in the augmentation is the sum over all vertices. -/
theorem vertexAugmentation_apply (x : V) (i : ι) :
    vertexAugmentation R ι K x i = ∑ v : Fin (K.len + 1), x (v, i) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, Finset.sum_add_distrib, hx, hy]
  | single p a =>
    obtain ⟨v, j⟩ := p
    rw [vertexAugmentation, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      Finset.sum_eq_single v]
    · simp [Finsupp.single_apply]
    · intro w _ hw
      simp [Prod.mk.injEq, Ne.symm hw]
    · simp

/-- A displacement generator maps to its vertex coefficient minus the same coefficient
at vertex zero. -/
def displacementToVertex : D →ₗ[R] V :=
  Finsupp.linearCombination R fun p ↦
    Finsupp.single (p.1.succ, p.2) 1 - Finsupp.single (0, p.2) 1

/-- The signed vertex coefficients of a single displacement. -/
@[simp]
theorem displacementToVertex_single (b : Fin K.len) (i : ι) (r : R) :
    displacementToVertex R ι K (Finsupp.single (b, i) r) =
      Finsupp.single (b.succ, i) r - Finsupp.single (0, i) r := by
  rw [displacementToVertex, Finsupp.linearCombination_single, smul_sub,
    Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The vertex-vector image of the displacement at `v`, including `v = 0`. -/
@[simp]
theorem displacementToVertex_displacementVector (v : Fin (K.len + 1)) (i : ι) :
    displacementToVertex R ι K (displacementVector R ι K v i) =
      Finsupp.single (v, i) 1 - Finsupp.single (0, i) 1 := by
  rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨b, rfl⟩ <;> simp

/-- Drop the coefficients at vertex zero, retaining exactly the displacement coefficients. -/
def vertexToDisplacement : V →ₗ[R] D :=
  Finsupp.lcomapDomain (fun p ↦ (p.1.succ, p.2)) (by
    rintro ⟨b, i⟩ ⟨c, j⟩ h
    have hv : b.succ = c.succ := congrArg Prod.fst h
    have hi : i = j := congrArg (fun p : Fin (K.len + 1) × ι ↦ p.2) h
    exact Prod.ext (Fin.succ_injective _ hv) hi)

/-- The coefficient at displacement block `b` is the original coefficient at vertex `b.succ`. -/
@[simp]
theorem vertexToDisplacement_apply (x : V) (b : Fin K.len) (i : ι) :
    vertexToDisplacement R ι K x (b, i) = x (b.succ, i) := rfl

private theorem drop_single_succ (b : Fin K.len) (i : ι) (r : R) :
    vertexToDisplacement R ι K (Finsupp.single (b.succ, i) r) = Finsupp.single (b, i) r :=
  Finsupp.comapDomain_single _ (b, i) r _

private theorem drop_single_zero (i : ι) (r : R) :
    vertexToDisplacement R ι K (Finsupp.single ((0 : Fin (K.len + 1)), i) r) = 0 := by
  apply Finsupp.comapDomain_single_of_notMem_range
  rintro ⟨⟨b, j⟩, h⟩
  exact Fin.succ_ne_zero b (congrArg Prod.fst h)

private theorem augmentation_comp_displacementToVertex :
    (vertexAugmentation R ι K).comp (displacementToVertex R ι K) = 0 := by
  apply Finsupp.lhom_ext
  rintro ⟨b, i⟩ r
  rw [LinearMap.comp_apply, displacementToVertex_single, map_sub, vertexAugmentation,
    Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    Finsupp.mapDomain_single, sub_self, LinearMap.zero_apply]

private theorem drop_comp_displacementToVertex :
    (vertexToDisplacement R ι K).comp (displacementToVertex R ι K) = LinearMap.id := by
  apply Finsupp.lhom_ext
  rintro ⟨b, i⟩ r
  simp only [LinearMap.comp_apply, displacementToVertex_single, map_sub, drop_single_succ,
    drop_single_zero, sub_zero, LinearMap.id_apply]

private theorem displacementToVertex_comp_drop :
    (displacementToVertex R ι K).comp (vertexToDisplacement R ι K) =
      LinearMap.id - (Finsupp.lmapDomain R R (fun i : ι ↦ ((0 : Fin (K.len + 1)), i))).comp
        (vertexAugmentation R ι K) := by
  apply Finsupp.lhom_ext
  rintro ⟨v, i⟩ r
  rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨b, rfl⟩
  · simp only [LinearMap.comp_apply, drop_single_zero, map_zero, LinearMap.sub_apply,
      LinearMap.id_apply, vertexAugmentation, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      sub_self]
  · simp only [LinearMap.comp_apply, drop_single_succ, displacementToVertex_single,
      LinearMap.sub_apply, LinearMap.id_apply, vertexAugmentation, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single]

/-- The free displacement module is the kernel of the sum of vertex coefficients in
each direction. The inverse forgets the vertex-zero coefficients. -/
def displacementAugmentationEquiv : D ≃ₗ[R] LinearMap.ker (vertexAugmentation R ι K) where
  toFun x := ⟨displacementToVertex R ι K x, by
    apply LinearMap.mem_ker.mpr
    exact LinearMap.congr_fun (augmentation_comp_displacementToVertex R ι K) x⟩
  invFun x := vertexToDisplacement R ι K x.val
  left_inv x := by
    exact LinearMap.congr_fun (drop_comp_displacementToVertex R ι K) x
  right_inv x := by
    apply Subtype.ext
    have h := LinearMap.congr_fun (displacementToVertex_comp_drop R ι K) x.val
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.mem_ker.mp x.property, map_zero, sub_zero] at h
    exact h
  map_add' x y := Subtype.ext (map_add (displacementToVertex R ι K) x y)
  map_smul' a x := Subtype.ext (map_smul (displacementToVertex R ι K) a x)

/-- The inclusion of the kernel sends the image displacement to its signed vertex vector. -/
@[simp]
theorem displacementAugmentationEquiv_apply (x : D) :
    (displacementAugmentationEquiv R ι K x).val = displacementToVertex R ι K x := rfl

/-- The inverse drops the vertex-zero coefficients, on every element of the kernel. -/
@[simp]
theorem displacementAugmentationEquiv_symm_apply (x : LinearMap.ker (vertexAugmentation R ι K))
    (b : Fin K.len) (i : ι) :
    (displacementAugmentationEquiv R ι K).symm x (b, i) = x.val (b.succ, i) := rfl

variable {K} {L : SimplexCategory}

/-- Pushing vertex coefficients forward along a simplex map preserves the sum in each direction. -/
theorem vertexAugmentation_comp_pushforward (θ : K ⟶ L) :
    (vertexAugmentation R ι L).comp
      (Finsupp.lmapDomain R R (fun p : Fin (K.len + 1) × ι ↦ (θ.toOrderHom p.1, p.2))) =
      vertexAugmentation R ι K := by
  rw [vertexAugmentation, vertexAugmentation, ← Finsupp.lmapDomain_comp]
  rfl

/-- The actual displacement rebase corresponds, under the signed vertex-vector inclusions,
to Finsupp pushforward along the underlying simplex vertex map. -/
theorem displacementToVertex_comp_rebaseLinear (θ : K ⟶ L) :
    (displacementToVertex R ι L).comp (rebaseLinear R ι θ) =
      (Finsupp.lmapDomain R R (fun p : Fin (K.len + 1) × ι ↦
        (θ.toOrderHom p.1, p.2))).comp (displacementToVertex R ι K) := by
  apply Finsupp.lhom_ext
  rintro ⟨b, i⟩ a
  have hs : Finsupp.single (b, i) a = a • displacementVector R ι K b.succ i := by
    rw [displacementVector_succ, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hs, map_smul, map_smul]
  congr 1
  simp only [LinearMap.comp_apply, rebaseLinear_displacementVector, map_sub,
    displacementToVertex_displacementVector, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    sub_sub_sub_cancel_right]

end PairwiseNeighbour
