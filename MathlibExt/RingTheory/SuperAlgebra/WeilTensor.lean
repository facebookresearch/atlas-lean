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
# Augmentation filtrations on Koszul tensor products

Ingredients for bounding ordered products in the augmentation kernel of a
Koszul-signed graded tensor product:

* parity-invariant augmentations have parity-stable ideal-power filtrations;
  under a supplied parity grading they kill odd elements and their filtrations
  are native-homogeneous, with no inverse of two;
* transported tensor images of factor submodules multiply into the tensor image
  of the factorwise products, using the Koszul multiplication rule and no
  commutativity;
* the scalar tensor augmentation `a ⊗ b ↦ f a * g b` of two grading-preserving
  scalar maps.

The total filtration and the uniform bound for the tensor augmentation kernel are
in `MathlibExt.RingTheory.SuperAlgebra.TensorFiltration`.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

universe u v w

namespace AlgHom

variable {R : Type u} [CommRing R] {A : Type v} [Ring A] [Algebra R A]

/-- A parity-invariant augmentation has parity-stable ideal-power filtration.
Here parity is any algebra endomorphism, not necessarily involutive. -/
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
`δ (p x) = δ x` for all `x` vanishes on every element negated by `p`. Neither an inverse of two
nor cancellation of two is assumed. -/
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

/-- Let `p` be an `R`-algebra endomorphism, over a commutative ring `R`, whose `+1` and `-1`
eigenspaces carry a supplied direct-sum grading, and let `δ : A →ₐ[R] R` satisfy
`δ (p x) = δ x`. Every step of the augmentation-ideal filtration of `δ` is homogeneous: it
contains both native parity projections of each of its elements. No inverse of two is
required. -/
theorem augmentationIdealFiltration_isHomogeneous (δ : A →ₐ[R] R) (p : A →ₐ[R] A)
    [GradedAlgebra p.parityPiece] (hδ : ∀ x, δ (p x) = δ x) (n : ℕ) :
    (δ.augmentationIdealFiltration n).IsHomogeneous p.parityPiece := by
  let K := LinearMap.ker δ.toLinearMap
  have hK (i : ZMod 2) {x : A} (hx : x ∈ K) :
      (DirectSum.decompose p.parityPiece x i : A) ∈ K := by
    have h1 : δ (DirectSum.decompose p.parityPiece x 1 : A) = 0 :=
      apply_eq_zero_of_mem_parityPiece_one δ p hδ (DirectSum.decompose p.parityPiece x 1).2
    rcases ZMod.eq_zero_or_one i with rfl | rfl
    · have hsum := GradedAlgebra.proj_zero_add_proj_one p.parityPiece x
      simp only [GradedAlgebra.proj_apply] at hsum
      have hx' : δ x = 0 := hx
      rw [← hsum, map_add, h1, add_zero] at hx'
      exact hx'
    · exact h1
  have hpow (m : ℕ) {x : A} (hx : x ∈ K ^ m) (i : ZMod 2) :
      (DirectSum.decompose p.parityPiece x i : A) ∈ K ^ m := by
    induction hx using Submodule.pow_induction_on_left' generalizing i with
    | algebraMap r =>
        have hr : algebraMap R A r ∈ p.parityPiece 0 := by
          rw [mem_parityPiece_zero, p.commutes]
        rcases ZMod.eq_zero_or_one i with rfl | rfl
        · rw [DirectSum.decompose_of_mem_same p.parityPiece hr]
          exact Submodule.algebraMap_mem r
        · rw [DirectSum.decompose_of_mem_ne p.parityPiece hr (by decide)]
          exact Submodule.zero_mem _
    | add x y m hx hy ihx ihy =>
        rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
        exact Submodule.add_mem _ (ihx i) (ihy i)
    | mem_mul a ha m x hx ih =>
        have ha0 := hK 0 ha
        have ha1 := hK 1 ha
        have hsum := GradedAlgebra.proj_zero_add_proj_one p.parityPiece a
        simp only [GradedAlgebra.proj_apply] at hsum
        have hmem0 := (DirectSum.decompose p.parityPiece a 0).2
        have hmem1 := (DirectSum.decompose p.parityPiece a 1).2
        rw [← hsum, add_mul, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
          _root_.pow_succ']
        rcases ZMod.eq_zero_or_one i with rfl | rfl
        · have e0 := DirectSum.coe_decompose_mul_add_of_left_mem p.parityPiece
            (b := x) (j := 0) hmem0
          have e1 := DirectSum.coe_decompose_mul_add_of_left_mem p.parityPiece
            (b := x) (j := 1) hmem1
          rw [show (0 + 0 : ZMod 2) = 0 from rfl] at e0
          rw [show (1 + 1 : ZMod 2) = 0 from rfl] at e1
          rw [e0, e1]
          exact Submodule.add_mem _ (Submodule.mul_mem_mul ha0 (ih 0))
            (Submodule.mul_mem_mul ha1 (ih 1))
        · have e0 := DirectSum.coe_decompose_mul_add_of_left_mem p.parityPiece
            (b := x) (j := 1) hmem0
          have e1 := DirectSum.coe_decompose_mul_add_of_left_mem p.parityPiece
            (b := x) (j := 0) hmem1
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
variable (p : A →ₐ[R] A) (q : B →ₐ[R] B)
variable [GradedAlgebra p.parityPiece] [GradedAlgebra q.parityPiece]

local notation "T" => p.parityPiece ᵍ⊗[R] q.parityPiece

/-- The image of the native tensor of two factor submodules, transported to the
Koszul tensor carrier by the native linear equivalence. This is a submodule,
not a subalgebra; no injectivity of the tensor inclusion is asserted. -/
def tensorSubmodule (U : Submodule R A) (V : Submodule R B) : Submodule R T :=
  (LinearMap.range (TensorProduct.mapIncl U V)).map
    (of R p.parityPiece q.parityPiece).toLinearMap

/-- A pure tensor of members belongs to the transported tensor submodule. -/
theorem tmul_mem_tensorSubmodule (U : Submodule R A) (V : Submodule R B)
    {a : A} {b : B} (ha : a ∈ U) (hb : b ∈ V) :
    (a ᵍ⊗ₜ[R] b : T) ∈ tensorSubmodule p q U V :=
  ⟨a ⊗ₜ[R] b, ⟨(⟨a, ha⟩ : U) ⊗ₜ[R] (⟨b, hb⟩ : V), rfl⟩, rfl⟩

/-- For factor submodules `U,U',V,V'`, their tensor images multiply into the image
of `U*U'` and `V*V'` if `U'` is parity-stable and `V` is native-homogeneous.
Supercommutativity, invertibility of two and finite-dimensionality are unnecessary. -/
theorem tensorSubmodule_mul_le
    (U U' : Submodule R A) (V V' : Submodule R B)
    (hU : Set.MapsTo p U' U') (hV : V.IsHomogeneous q.parityPiece) :
    tensorSubmodule p q U V * tensorSubmodule p q U' V' ≤
      tensorSubmodule p q (U * U') (V * V') := by
  rw [Submodule.mul_le]
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩ _ ⟨_, ⟨y, rfl⟩, rfl⟩
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
      induction y using TensorProduct.inductionOn with
      | tmul c d =>
          change (a : A) ᵍ⊗ₜ[R] (b : B) * (c : A) ᵍ⊗ₜ[R] (d : B) ∈ _
          rw [tmul_mul_parity p q]
          exact Submodule.add_mem _
            (tmul_mem_tensorSubmodule p q _ _
              (Submodule.mul_mem_mul a.property c.property)
              (Submodule.mul_mem_mul (hV 0 b.property) d.property))
            (tmul_mem_tensorSubmodule p q _ _
              (Submodule.mul_mem_mul a.property (hU c.property))
              (Submodule.mul_mem_mul (hV 1 b.property) d.property))
      | add y z hy hz =>
          simp only [map_add, mul_add]
          exact Submodule.add_mem _ hy hz
  | add x z hx hz =>
      simp only [map_add, add_mul]
      exact Submodule.add_mem _ hx hz

variable [GradedAlgebra (AlgHom.id R R).parityPiece]

/-- Tensor augmentation from two native grading-preserving scalar maps over a
commutative ring `R` with caller-supplied identity-parity eigenspace grading.
It is the native graded lift `a ⊗ b ↦ f a * g b`; no inverse of two is required. -/
def tensorAugmentation
    (f : p.parityPiece →ₐᵍ[R] (AlgHom.id R R).parityPiece)
    (g : q.parityPiece →ₐᵍ[R] (AlgHom.id R R).parityPiece) : T →ₐ[R] R :=
  lift p.parityPiece q.parityPiece f.toAlgHom g.toAlgHom (fun {i j} a b ↦ by
    have hfa : f.toAlgHom (a : A) ∈ (AlgHom.id R R).parityPiece i := f.map_mem a.property
    have hgb : g.toAlgHom (b : B) ∈ (AlgHom.id R R).parityPiece j := g.map_mem b.property
    simpa only [mul_comm i j] using
      (SuperAlgebra.ofCommRing R R).mul_comm_of_mem hfa hgb)

/-- Over a commutative ring `R` with caller-supplied factor and scalar
identity-parity eigenspace gradings, tensor augmentation sends a pure tensor
`a ⊗ b` to `f a * g b`; no inverse of two is required. -/
@[simp]
theorem tensorAugmentation_tmul
    (f : p.parityPiece →ₐᵍ[R] (AlgHom.id R R).parityPiece)
    (g : q.parityPiece →ₐᵍ[R] (AlgHom.id R R).parityPiece) (a : A) (b : B) :
    tensorAugmentation p q f g (a ᵍ⊗ₜ[R] b) = f a * g b := rfl

end GradedTensorProduct
