/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.SuperAlgebra.WeilAlgebra
public import MathlibExt.RingTheory.SuperAlgebra.GradedTensor
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Submodule

/-!
# Augmentation filtrations on native Koszul tensors

The tensor statements use arbitrary native `ZMod 2` factor gradings. Tensor
submodule images multiply using the actual Koszul rule and an explicit
homogeneity hypothesis, rather than identifying native pieces with eigenspaces.

Scalar tensor augmentation uses the trivial scalar grading (all scalars even,
zero odd piece), not the coincident identity-parity eigenspaces. Its inputs are
actual graded maps, so odd-piece vanishing is retained in characteristic two.
The total uniform tensor augmentation-kernel nilpotence bound is not stated here.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

universe u v w

namespace AlgHom

variable {R : Type u} [CommRing R] {A : Type v} [Ring A] [Algebra R A]

/-- A parity-invariant augmentation has a parity-stable ideal-power filtration.
Here parity is any algebra endomorphism, not necessarily involutive or graded. -/
theorem augmentationIdealFiltration_parity_mem (p : A →ₐ[R] A)
    (δ : A →ₐ[R] R) (hδ : ∀ x, δ (p x) = δ x) (n : ℕ) {x : A}
    (hx : x ∈ δ.augmentationIdealFiltration n) : p x ∈ δ.augmentationIdealFiltration n := by
  cases n with
  | zero => simp
  | succ n =>
      rw [δ.augmentationIdealFiltration_eq_kernel_pow (Nat.succ_ne_zero n)] at hx ⊢
      have hpow (m : ℕ) {y : A} (hy : y ∈ LinearMap.ker δ.toLinearMap ^ m) :
          p y ∈ LinearMap.ker δ.toLinearMap ^ m := by
        induction hy using Submodule.pow_induction_on_left' with
        | algebraMap r =>
            rw [p.commutes]
            exact Submodule.algebraMap_mem r
        | add x y i hx hy ihx ihy =>
            rw [map_add]
            exact Submodule.add_mem _ ihx ihy
        | mem_mul a ha i x hx ih =>
            rw [map_mul, _root_.pow_succ']
            have hpa : p a ∈ LinearMap.ker δ.toLinearMap := by
              change δ (p a) = 0
              rw [hδ]
              exact LinearMap.mem_ker.mp ha
            exact Submodule.mul_mem_mul hpa ih
      exact hpow (n + 1) hx

/-- With two invertible in `R`, projections of an element of a parity-invariant
augmentation filtration remain in that filtration step. This is the eigenspace
specialization; a supplied eigenspace grading forces two-torsion-freeness of `A`. -/
theorem augmentationIdealFiltration_isHomogeneous (δ : A →ₐ[R] R) (p : A →ₐ[R] A)
    [GradedAlgebra p.parityPiece] [Invertible (2 : R)]
    (hδ : ∀ x, δ (p x) = δ x) (n : ℕ) :
    (δ.augmentationIdealFiltration n).IsHomogeneous p.parityPiece := by
  intro i x hx
  change GradedAlgebra.proj p.parityPiece i x ∈ δ.augmentationIdealFiltration n
  have hp : p x ∈ δ.augmentationIdealFiltration n :=
    augmentationIdealFiltration_parity_mem p δ hδ n hx
  rcases ZMod.eq_zero_or_one i with rfl | rfl
  · rw [p.parity_proj_zero_formula]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ hx hp)
  · rw [p.parity_proj_one_formula]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hx hp)

end AlgHom

namespace GradedTensorProduct

variable {R : Type u} [CommRing R]
variable {A : Type v} [Ring A] [Algebra R A]
variable {B : Type w} [Ring B] [Algebra R B]
variable (𝒜 : ZMod 2 → Submodule R A) (ℬ : ZMod 2 → Submodule R B)
variable [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

local notation "T" => 𝒜 ᵍ⊗[R] ℬ

/-- The image of the native tensor of factor submodules, transported to the
Koszul carrier by its native linear equivalence `of`. This is a submodule,
not a subalgebra, and injectivity of the inclusion tensor is not asserted. -/
def tensorSubmodule (U : Submodule R A) (V : Submodule R B) : Submodule R T :=
  (LinearMap.range (TensorProduct.mapIncl U V)).map (of R 𝒜 ℬ).toLinearMap

/-- A pure tensor of submodule members belongs to their transported tensor image. -/
theorem tmul_mem_tensorSubmodule (U : Submodule R A) (V : Submodule R B)
    {a : A} {b : B} (ha : a ∈ U) (hb : b ∈ V) :
    (a ᵍ⊗ₜ[R] b : T) ∈ tensorSubmodule 𝒜 ℬ U V :=
  ⟨a ⊗ₜ[R] b, ⟨(⟨a, ha⟩ : U) ⊗ₜ[R] (⟨b, hb⟩ : V), rfl⟩, rfl⟩

/-- Tensor images of `U,V` and `U',V'` multiply into the image of `U*U',V*V'`
if `U'` is stable under the native grade involution and `V` is homogeneous for
its actual grading. Arbitrary factor gradings are used, with no signed
commutativity, field, inverse of two or two-cancellation assumption. -/
theorem tensorSubmodule_mul_le (U U' : Submodule R A) (V V' : Submodule R B)
    (hU : Set.MapsTo (GradedAlgebra.gradeInvolution 𝒜) U' U') (hV : V.IsHomogeneous ℬ) :
    tensorSubmodule 𝒜 ℬ U V * tensorSubmodule 𝒜 ℬ U' V' ≤
      tensorSubmodule 𝒜 ℬ (U * U') (V * V') := by
  rw [Submodule.mul_le]
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩ _ ⟨_, ⟨y, rfl⟩, rfl⟩
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
      induction y using TensorProduct.inductionOn with
      | tmul c d =>
          change (a : A) ᵍ⊗ₜ[R] (b : B) * (c : A) ᵍ⊗ₜ[R] (d : B) ∈ _
          rw [tmul_mul_parity 𝒜 ℬ]
          exact Submodule.add_mem _
            (tmul_mem_tensorSubmodule 𝒜 ℬ _ _
              (Submodule.mul_mem_mul a.property c.property)
              (Submodule.mul_mem_mul (hV 0 b.property) d.property))
            (tmul_mem_tensorSubmodule 𝒜 ℬ _ _
              (Submodule.mul_mem_mul a.property (hU c.property))
              (Submodule.mul_mem_mul (hV 1 b.property) d.property))
      | add y z hy hz =>
          simp only [map_add, mul_add]
          exact Submodule.add_mem _ hy hz
  | add x z hx hz =>
      simp only [map_add, add_mul]
      exact Submodule.add_mem _ hx hz

/-- Scalar tensor augmentation from actual graded scalar maps uses the trivial
scalar grading, with all scalars even. It sends `a ⊗ b` to `f a * g b` and works
in every characteristic. Unlike the identity-parity eigenspace grading, this
scalar grading requires no two-torsion-freeness. If the factor families are
chosen as parity eigenspaces, their supplied gradings do force cancellation of two. -/
def tensorAugmentation (f : 𝒜 →ₐᵍ[R] GradedAlgebra.trivialGrading R R)
    (g : ℬ →ₐᵍ[R] GradedAlgebra.trivialGrading R R) : T →ₐ[R] R :=
  (parityLift 𝒜 ℬ (GradedAlgebra.trivialGrading R R)
    (by
      intro i j x y hx hy
      exact GradedAlgebra.trivialGrading_sign hx hy) f g).toAlgHom

/-- Tensor augmentation has the scalar-product formula on pure tensors for
arbitrary native factor gradings and the trivial scalar grading, in every characteristic. -/
@[simp]
theorem tensorAugmentation_tmul (f : 𝒜 →ₐᵍ[R] GradedAlgebra.trivialGrading R R)
    (g : ℬ →ₐᵍ[R] GradedAlgebra.trivialGrading R R) (a : A) (b : B) :
    tensorAugmentation 𝒜 ℬ f g (a ᵍ⊗ₜ[R] b) = f a * g b := rfl

end GradedTensorProduct
