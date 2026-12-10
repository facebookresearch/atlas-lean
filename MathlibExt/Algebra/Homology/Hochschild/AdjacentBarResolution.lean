/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.Algebra.Homology.Hochschild.AdjacentBarEnveloping
public import MathlibExt.Algebra.Homology.Hochschild.NonUnital.ConnesBoundary
public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitExact
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Projective

/-!
# The enveloping bar resolution

Let k be a commutative ring, A an associative unital k-algebra and
E = A ⊗[k] Aᵐᵒᵖ. The adjacent-product bar complex has
P_n = A ⊗[k] A^{⊗(n+1)} with the outer E-action, and the augmentation
P_0 → A sends a ⊗ b to ab. Front-unit insertion contracts the
ground-linear b′ complex; it proves exactness of the E-module augmented
bar without assuming that A is projective over k.

If A is projective over k, the coordinate P_n ≃ E ⊗[k] A^{⊗n}
makes every P_n projective over E. The resulting augmented complex is a
projective resolution of the lifted regular E-module A. Polynomial
algebras with arbitrary variable types satisfy the ground projectivity
condition. The object carrier universe is max{u,v} for k : Type u and
A : Type v.

Reference: J.-L. Loday, Cyclic Homology, §1.1, for the augmented algebra
bar complex. Exactness and projectivity here use the pinned Mathlib
homotopy, tensor-product and projective-resolution interfaces.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped TensorProduct

universe u v

namespace ModuleCat.Algebra.Hochschild.AdjacentBar

variable (k : Type u) [CommRing k] (A : Type v) [Ring A] [Algebra k A]

/-- Let k be commutative and A a unital k-algebra. Front-unit insertion
s_n(a₀ ⊗ ⋯ ⊗ a_n) = 1 ⊗ a₀ ⊗ ⋯ ⊗ a_n contracts the
ground b′ complex: b′ s + s b′ = id. -/
def bPrimeGroundContraction :
    Homotopy (𝟙 (NonUnital.bPrimeComplex k A)) 0 :=
  NonUnital.bPrimeContraction k A

/-- For a commutative ring k and a unital k-algebra A, the homology
objects of the ground b′ complex vanish in every degree, because
front-unit insertion contracts its identity chain map. -/
theorem bPrimeGround_acyclic : (NonUnital.bPrimeComplex k A).Acyclic :=
  HomologicalComplex.acyclic_of_homotopy_id_zero (bPrimeGroundContraction k A)

/-- For a commutative ring k and a unital k-algebra A, the augmentation
P₀ → ULift A, a ⊗ b ↦ ULift(ab), is surjective. A preimage of
ULift(a) is a ⊗ 1. The source has the outer A ⊗[k] Aᵐᵒᵖ-action
and the target has its regular action. -/
theorem envelopingBarAugmentation_surjective :
    Function.Surjective (envelopingBarAugmentation k A).hom := by
  intro a
  refine ⟨a.down ⊗ₜ[k] PiTensorProduct.tprod k (fun _ : Fin 1 => (1 : A)), ?_⟩
  erw [envelopingBarAugmentation_apply, underlyingBarAugmentationLinear_tprod, mul_one]
  exact ULift.up_down a

/-- Let k be commutative, A a unital k-algebra and E = A ⊗[k] Aᵐᵒᵖ.
The augmented E-module bar is exact at P₀:
im(d₁ : P₁ → P₀) = ker(ε : P₀ → ULift A), where
d₁(a ⊗ b ⊗ c) = ab ⊗ c − a ⊗ bc and ε(a ⊗ b) = ULift(ab). -/
theorem envelopingBarAugmentation_exact :
    (ShortComplex.mk ((envelopingBar k A).d 1 0) (envelopingBarAugmentation k A)
      (envelopingBar_d_augmentation k A)).Exact := by
  let B := NonUnital.bPrimeComplex k A
  have h := bPrimeGround_acyclic k A 1
  rw [HomologicalComplex.exactAt_iff' B 2 1 0 (by simp) (by simp)] at h
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro x hx
  have hx0 : underlyingBarAugmentationLinear k A x = 0 := by
    have hv := envelopingBarAugmentation_apply k A x
    rw [hx] at hv
    exact congrArg ULift.down hv.symm
  have hx1 : (B.d 1 0).hom x = 0 := by
    apply (underlyingBarZeroCoordinate k A).injective
    change underlyingBarAugmentationLinear k A x = underlyingBarZeroCoordinate k A 0
    rw [hx0, map_zero]
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp h x hx1
  refine ⟨y, ?_⟩
  change ((envelopingBar k A).d 1 0).hom y = x
  erw [envelopingBar_d_apply]
  change (B.d 2 1).hom y = x
  exact hy

/-- For a commutative ring k, a unital k-algebra A and n ≥ 0, the
E = A ⊗[k] Aᵐᵒᵖ-module bar is exact in degree n+1:
im(d_{n+2}) = ker(d_{n+1}). Its boundary alternates adjacent
multiplications; no ground projectivity assumption is needed. -/
theorem envelopingBar_exactAt_succ (n : ℕ) : (envelopingBar k A).ExactAt (n + 1) := by
  let B := NonUnital.bPrimeComplex k A
  have h := bPrimeGround_acyclic k A (n + 2)
  rw [HomologicalComplex.exactAt_iff' B (n + 3) (n + 2) (n + 1) (by simp) (by simp)] at h
  rw [HomologicalComplex.exactAt_iff' (envelopingBar k A) (n + 2) (n + 1) n (by simp) (by simp)]
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro x hx
  have hxB : (B.d (n + 2) (n + 1)).hom x = 0 := by
    have hv := envelopingBar_d_apply k A n x
    change ((envelopingBar k A).d (n + 1) n).hom x = (B.d (n + 2) (n + 1)).hom x at hv
    exact hv.symm.trans hx
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp h x hxB
  refine ⟨y, ?_⟩
  have hv := envelopingBar_d_apply k A (n + 1) y
  change ((envelopingBar k A).d (n + 2) (n + 1)).hom y = (B.d (n + 3) (n + 2)).hom y at hv
  exact hv.trans hy

/-- Let k be commutative and A a unital k-algebra. The augmentation
ε(a ⊗ b) = ULift(ab) defines an E = A ⊗[k] Aᵐᵒᵖ-linear chain
map from the adjacent-product bar to the regular module ULift A
concentrated in degree zero. -/
def envelopingBarAugmentationMap :
    envelopingBar k A ⟶ (ChainComplex.single₀ (ModuleCat.{max u v} (EnvelopingAlgebra k A))).obj
      (regularEnvelopingTarget k A) :=
  (ChainComplex.toSingle₀Equiv (envelopingBar k A) (regularEnvelopingTarget k A)).symm
    ⟨envelopingBarAugmentation k A, envelopingBar_d_augmentation k A⟩

/-- For a commutative ring k and a unital k-algebra A, the degree-zero
component of the bar augmentation chain map is multiplication
a ⊗ b ↦ ULift(ab), with the outer enveloping action on the source
and the regular enveloping action on the target. -/
theorem envelopingBarAugmentationMap_f_zero :
    (envelopingBarAugmentationMap k A).f 0 = envelopingBarAugmentation k A :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

/-- For a commutative ring k and a unital k-algebra A, the augmentation
from the E = A ⊗[k] Aᵐᵒᵖ-module bar to ULift A in degree zero is
a quasi-isomorphism. Exactness in positive degrees and the exact,
surjective degree-zero augmentation suffice; A need not be projective over k. -/
instance envelopingBarAugmentationMap_quasiIso : QuasiIso (envelopingBarAugmentationMap k A) := by
  constructor
  intro n
  cases n with
  | zero =>
    rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
    · constructor
      · change (ShortComplex.mk ((envelopingBar k A).d 1 0)
          ((envelopingBarAugmentationMap k A).f 0) _).Exact
        simp only [envelopingBarAugmentationMap_f_zero] at ⊢
        exact envelopingBarAugmentation_exact k A
      · change Epi ((envelopingBarAugmentationMap k A).f 0)
        rw [envelopingBarAugmentationMap_f_zero]
        exact (ModuleCat.epi_iff_surjective _).mpr (envelopingBarAugmentation_surjective k A)
    all_goals rfl
  | succ n =>
    rw [quasiIsoAt_iff_exactAt']
    · exact envelopingBar_exactAt_succ k A n
    · exact ChainComplex.exactAt_succ_single_obj (regularEnvelopingTarget k A) n

/-- Let k be commutative, A a unital k-algebra and E = A ⊗[k] Aᵐᵒᵖ.
The degree-n bar module has an E-linear coordinate
P_n ≃ E ⊗[k] A^{⊗n}. It separates the first and last factors into
a₀ ⊗ a_{n+1}ᵐᵒᵖ and keeps the n middle factors in order. -/
def envelopingBarDegreeEquivBaseChange (n : ℕ) :
    envelopingBarDegree k A n ≃ₗ[EnvelopingAlgebra k A]
      (EnvelopingAlgebra k A) ⊗[k] TensorPower k n A where
  toFun := TensorPower.outerCoordinate k A n
  invFun := (TensorPower.outerCoordinate k A n).symm
  left_inv := (TensorPower.outerCoordinate k A n).symm_apply_apply
  right_inv := (TensorPower.outerCoordinate k A n).apply_symm_apply
  map_add' := (TensorPower.outerCoordinate k A n).map_add
  map_smul' z x := by
    change TensorPower.outerCoordinate k A n
      (TensorPower.outerRepresentation k A n z (x : A ⊗[k] TensorPower k (n + 1) A)) =
      z • TensorPower.outerCoordinate k A n (x : A ⊗[k] TensorPower k (n + 1) A)
    erw [TensorPower.outerRepresentation_apply, LinearEquiv.apply_symm_apply]

/-- For a commutative ring k, a unital k-algebra A and n ≥ 0, the
E-linear bar coordinate sends a₀ ⊗ a₁ ⊗ ⋯ ⊗ a_{n+1} to
(a₀ ⊗ a_{n+1}ᵐᵒᵖ) ⊗ (a₁ ⊗ ⋯ ⊗ a_n). The last factor
becomes the opposite right factor of E = A ⊗[k] Aᵐᵒᵖ. -/
theorem envelopingBarDegreeEquivBaseChange_tprod (n : ℕ) (a₀ : A) (a : Fin (n + 1) → A) :
    envelopingBarDegreeEquivBaseChange k A n (a₀ ⊗ₜ[k] PiTensorProduct.tprod k a) =
      (a₀ ⊗ₜ[k] MulOpposite.op (a (Fin.last n))) ⊗ₜ[k] PiTensorProduct.tprod k (Fin.init a) :=
  TensorPower.outerCoordinate_tprod k A n a₀ a

/-- For a commutative ring k and a unital k-algebra A projective as a
k-module, every finite tensor power A^{⊗n} is projective over k,
including A^{⊗0} ≃ k. -/
theorem tensorPower_projective [Module.Projective k A] (n : ℕ) :
    Module.Projective k (TensorPower k n A) := by
  induction n with
  | zero => exact Module.Projective.of_equiv' (TensorPower.zeroEquiv k A).symm
  | succ n hn =>
    letI : Module.Projective k (TensorPower k n A) := hn
    letI : Module.Projective k (A ⊗[k] TensorPower k n A) :=
      Module.Projective.tensorProduct (R := k) (R₀ := k) (M := A) (N := TensorPower k n A)
    exact Module.Projective.of_equiv' (TensorPower.consEquiv k A n)

/-- Let k be commutative and A a unital k-algebra projective over k.
Every degree-n bar term P_n is projective over E = A ⊗[k] Aᵐᵒᵖ,
using its E-linear coordinate P_n ≃ E ⊗[k] A^{⊗n}. -/
theorem envelopingBarDegree_projective [Module.Projective k A] (n : ℕ) :
    Projective ((envelopingBar k A).X n) := by
  letI : Module.Projective k (TensorPower k n A) := tensorPower_projective k A n
  letI : Module.Projective (EnvelopingAlgebra k A)
      ((EnvelopingAlgebra k A) ⊗[k] TensorPower k n A) :=
    Module.Projective.tensorProduct (R := EnvelopingAlgebra k A) (R₀ := k)
      (M := EnvelopingAlgebra k A) (N := TensorPower k n A)
  letI : Module.Projective (EnvelopingAlgebra k A) ((envelopingBar k A).X n) :=
    Module.Projective.of_equiv' (envelopingBarDegreeEquivBaseChange k A n).symm
  infer_instance

/-- For a commutative ring k and a unital k-algebra A projective over k,
the adjacent-product bar, with its outer E = A ⊗[k] Aᵐᵒᵖ-action
and augmentation a ⊗ b ↦ ULift(ab), is a projective resolution
of the lifted regular E-module A. -/
def envelopingBarProjectiveResolution [Module.Projective k A] :
    ProjectiveResolution (regularEnvelopingTarget k A) where
  complex := envelopingBar k A
  projective := envelopingBarDegree_projective k A
  π := envelopingBarAugmentationMap k A
  quasiIso := envelopingBarAugmentationMap_quasiIso k A

/-- For a commutative ring k and a unital k-algebra A projective over k,
the chain complex of the enveloping bar projective resolution is
P_n = A ⊗[k] A^{⊗(n+1)} with its outer action and adjacent boundary. -/
theorem envelopingBarProjectiveResolution_complex [Module.Projective k A] :
    (envelopingBarProjectiveResolution k A).complex = envelopingBar k A := rfl

/-- For a commutative ring k and a unital k-algebra A projective over k,
the augmentation of its enveloping bar projective resolution is
the chain map whose degree-zero value is a ⊗ b ↦ ULift(ab). -/
theorem envelopingBarProjectiveResolution_π [Module.Projective k A] :
    (envelopingBarProjectiveResolution k A).π = envelopingBarAugmentationMap k A := rfl

/-- For a commutative ring k and any variable type σ, the adjacent-product
bar of A = MvPolynomial σ k gives a projective resolution of its
regular E = A ⊗[k] Aᵐᵒᵖ-module ULift A. Polynomial freeness
supplies projectivity over k, without a finite-variable assumption. -/
def polynomialEnvelopingBarProjectiveResolution (σ : Type v) :
    ProjectiveResolution (regularEnvelopingTarget k (MvPolynomial σ k)) := by
  letI : Module.Projective k (MvPolynomial σ k) := inferInstance
  exact envelopingBarProjectiveResolution k (MvPolynomial σ k)

/-- For a commutative ring k and any variable type σ, the polynomial
enveloping bar resolution has augmentation a ⊗ b ↦ ULift(ab),
the multiplication chain map to the lifted regular enveloping module. -/
theorem polynomialEnvelopingBarProjectiveResolution_π (σ : Type v) :
    (polynomialEnvelopingBarProjectiveResolution k σ).π =
      envelopingBarAugmentationMap k (MvPolynomial σ k) := rfl

end ModuleCat.Algebra.Hochschild.AdjacentBar
