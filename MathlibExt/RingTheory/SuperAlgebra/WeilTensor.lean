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

An augmentation that vanishes on the odd piece of an arbitrary native grading has
homogeneous augmentation-ideal filtration steps, in every characteristic. For a
supplied eigenspace grading, a parity-invariant augmentation vanishes on the odd
piece.

Scalar tensor augmentation uses the trivial scalar grading (all scalars even,
zero odd piece), not the coincident identity-parity eigenspaces. Its inputs are
actual graded maps, so odd-piece vanishing is retained in characteristic two.
The total filtration and the uniform tensor augmentation-kernel nilpotence bound
are in `MathlibExt.RingTheory.SuperAlgebra.TensorFiltration`.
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

/-- Let `p` be an `R`-algebra endomorphism, over a commutative ring `R`, whose `+1` and `-1`
eigenspaces carry a supplied direct-sum grading. An `R`-algebra map `δ : A →ₐ[R] R` with
`δ (p x) = δ x` for all `x` vanishes on every element negated by `p`, the odd piece of that
grading. Neither an inverse of two nor cancellation of two is assumed; the supplied grading itself
forces `A` to be two-torsion-free. -/
theorem apply_eq_zero_of_mem_parityPiece_one (δ : A →ₐ[R] R) (p : A →ₐ[R] A)
    [GradedAlgebra p.parityPiece] (hδ : ∀ x, δ (p x) = δ x) {x : A}
    (hx : x ∈ p.parityPiece 1) : δ x = 0 := by
  have hneg : -δ x = δ x := by
    rw [← map_neg, ← (p.mem_parityPiece_one x).mp hx, hδ]
  have h0 : algebraMap R A (δ x) ∈ p.parityPiece 0 := by
    rw [mem_parityPiece_zero, p.commutes]
  have h1 : algebraMap R A (δ x) ∈ p.parityPiece 1 := by
    rw [mem_parityPiece_one, p.commutes, ← map_neg, hneg]
  have hzero : algebraMap R A (δ x) = 0 := by
    rw [← DirectSum.decompose_of_mem_same p.parityPiece h0,
      DirectSum.decompose_of_mem_ne p.parityPiece h1 (by decide)]
  simpa [hzero] using (δ.commutes (δ x)).symm

/-- Let `𝒜` be an arbitrary native `ZMod 2` grading of an associative algebra `A` over a
commutative ring `R`, and let `δ : A →ₐ[R] R` vanish on the odd piece `𝒜 1`. Every step of the
augmentation-ideal filtration of `δ` is homogeneous for `𝒜`: it contains both native projections
of each of its elements. Neither an inverse of two nor cancellation of two is assumed, so this
holds in characteristic two. -/
theorem augmentationIdealFiltration_isHomogeneous (δ : A →ₐ[R] R)
    (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜] (hodd : ∀ x ∈ 𝒜 1, δ x = 0) (n : ℕ) :
    (δ.augmentationIdealFiltration n).IsHomogeneous 𝒜 := by
  let K := LinearMap.ker δ.toLinearMap
  have hK (i : ZMod 2) {x : A} (hx : x ∈ K) :
      (DirectSum.decompose 𝒜 x i : A) ∈ K := by
    have h1 : δ (DirectSum.decompose 𝒜 x 1 : A) = 0 :=
      hodd _ (DirectSum.decompose 𝒜 x 1).2
    rcases ZMod.eq_zero_or_one i with rfl | rfl
    · have hsum := GradedAlgebra.proj_zero_add_proj_one 𝒜 x
      simp only [GradedAlgebra.proj_apply] at hsum
      have hx' : δ x = 0 := hx
      rw [← hsum, map_add, h1, add_zero] at hx'
      exact hx'
    · exact h1
  have hpow (m : ℕ) {x : A} (hx : x ∈ K ^ m) (i : ZMod 2) :
      (DirectSum.decompose 𝒜 x i : A) ∈ K ^ m := by
    induction hx using Submodule.pow_induction_on_left' generalizing i with
    | algebraMap r =>
        have hr : algebraMap R A r ∈ 𝒜 0 := SetLike.algebraMap_mem_graded 𝒜 r
        rcases ZMod.eq_zero_or_one i with rfl | rfl
        · rw [DirectSum.decompose_of_mem_same 𝒜 hr]
          exact Submodule.algebraMap_mem r
        · rw [DirectSum.decompose_of_mem_ne 𝒜 hr (by decide)]
          exact Submodule.zero_mem _
    | add x y m hx hy ihx ihy =>
        rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
        exact Submodule.add_mem _ (ihx i) (ihy i)
    | mem_mul a ha m x hx ih =>
        have ha0 := hK 0 ha
        have ha1 := hK 1 ha
        have hsum := GradedAlgebra.proj_zero_add_proj_one 𝒜 a
        simp only [GradedAlgebra.proj_apply] at hsum
        have hmem0 := (DirectSum.decompose 𝒜 a 0).2
        have hmem1 := (DirectSum.decompose 𝒜 a 1).2
        rw [← hsum, add_mul, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
          _root_.pow_succ']
        rcases ZMod.eq_zero_or_one i with rfl | rfl
        · have e0 := DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 (b := x) (j := 0) hmem0
          have e1 := DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 (b := x) (j := 1) hmem1
          rw [show (0 + 0 : ZMod 2) = 0 from rfl] at e0
          rw [show (1 + 1 : ZMod 2) = 0 from rfl] at e1
          rw [e0, e1]
          exact Submodule.add_mem _ (Submodule.mul_mem_mul ha0 (ih 0))
            (Submodule.mul_mem_mul ha1 (ih 1))
        · have e0 := DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 (b := x) (j := 1) hmem0
          have e1 := DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 (b := x) (j := 0) hmem1
          rw [show (0 + 1 : ZMod 2) = 1 from rfl] at e0
          rw [show (1 + 0 : ZMod 2) = 1 from rfl] at e1
          rw [e0, e1]
          exact Submodule.add_mem _ (Submodule.mul_mem_mul ha0 (ih 1))
            (Submodule.mul_mem_mul ha1 (ih 0))
  cases n with
  | zero =>
      intro i x _
      rw [augmentationIdealFiltration_zero]
      exact Submodule.mem_top
  | succ n =>
      rw [δ.augmentationIdealFiltration_eq_kernel_pow (Nat.succ_ne_zero n)]
      intro i x hx
      exact hpow (n + 1) hx i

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
