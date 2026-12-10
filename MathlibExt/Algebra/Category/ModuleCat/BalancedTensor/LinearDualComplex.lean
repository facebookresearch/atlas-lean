/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.BalancedTensor.GroundLinearAdjunction
public import MathlibExt.Algebra.Homology.HomologicalComplex.LinearDualHomology
public import Mathlib.CategoryTheory.Abelian.Ext

/-!
# Balanced tensor and ground-linear dual cochains

For a right module `N` over a ground algebra `A` and a ground target `I`,
the ground-linear balanced tensor–Hom adjunction identifies the actual
linear Hom cochains of every left-module complex with the ground-linear
dual of its balanced tensor complex. Both differentials are positive
precomposition with the original chain boundary.

The isomorphism is natural in the original left complex, the arbitrary
right coefficient and the ground target. It requires neither projectivity
of complex terms nor a target action by the algebra. This is the cochain
comparison used to compute projective CE Ext–Tor duality.
-/

@[expose] public section
noncomputable section

universe uk uA v

open CategoryTheory MulOpposite Opposite
open scoped ModuleCat.Algebra

namespace ModuleCat.BalancedTensor

variable (k : Type uk) [CommRing k] (A : Type uA) [Ring A] [Algebra k A]
  (N : ModuleCat.{max uk uA v} Aᵐᵒᵖ) (I : ModuleCat.{max uk uA v} k)

local instance tensorDual_additive (Q : ModuleCat.{max uk uA v} Aᵐᵒᵖ) :
    (functor k A Q : ModuleCat.{max uk uA v} A ⥤ ModuleCat.{max uk uA v} k).Additive :=
  additive k A Q

/-- Ground-linear coordinates from the actual algebra Hom group to the
actual ground Hom group out of balanced tensor. -/
def groundBalancedDualEquiv (X : ModuleCat.{max uk uA v} A) :
    (X ⟶ rightCoefficientHom k A N I) ≃ₗ[k] ((functor k A N).obj X ⟶ I) :=
  (ModuleCat.homLinearEquiv (S := k)).trans
    ((groundTensorHomEquiv k A N X I).trans (ModuleCat.homLinearEquiv (S := k)).symm)

/-- The coordinate evaluates the original algebra-linear map on a pure
balanced representative. -/
@[simp]
theorem groundBalancedDualEquiv_mk (X : ModuleCat.{max uk uA v} A)
    (f : X ⟶ rightCoefficientHom k A N I) (n : N) (x : X) :
    (groundBalancedDualEquiv k A N I X f).hom (TensorProduct.Balanced.mk k A N X n x) =
      f.hom x n :=
  groundTensorHomEquiv_mk k A N X I f.hom n x

/-- Coordinates commute with every left-module map by precomposition. -/
theorem groundBalancedDualEquiv_naturality_left
    {X Y : ModuleCat.{max uk uA v} A} (u : X ⟶ Y)
    (f : Y ⟶ rightCoefficientHom k A N I) :
    groundBalancedDualEquiv k A N I X (u ≫ f) =
      (functor k A N).map u ≫ groundBalancedDualEquiv k A N I Y f := by
  apply ModuleCat.hom_ext
  apply TensorProduct.Balanced.hom_ext
  intro n x
  rw [groundBalancedDualEquiv_mk]
  change f.hom (u.hom x) n = (groundBalancedDualEquiv k A N I Y f).hom
    ((ModuleCat.BalancedTensor.map k A N u).hom (TensorProduct.Balanced.mk k A N X n x))
  rw [ModuleCat.BalancedTensor.map_mk, groundBalancedDualEquiv_mk]

/-- The actual tensor–Hom isomorphism of cochain complexes, preserving
positive precomposition with every original chain component. -/
def groundBalancedDualComplexIso
    (P : ChainComplex (ModuleCat.{max uk uA v} A) ℕ) :
    HomologicalComplex.linearDualComplex k (ModuleCat.{max uk uA v} A)
        (rightCoefficientHom k A N I) (ComplexShape.down ℕ) P ≅
      HomologicalComplex.linearDualComplex k (ModuleCat.{max uk uA v} k) I
        (ComplexShape.down ℕ)
          (((functor k A N : ModuleCat.{max uk uA v} A ⥤ ModuleCat.{max uk uA v} k)
            .mapHomologicalComplex (ComplexShape.down ℕ)).obj P) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (groundBalancedDualEquiv k A N I (P.X n)).toModuleIso) (by
      intro i j hij
      apply ModuleCat.hom_ext
      ext f
      change groundBalancedDualEquiv k A N I (P.X j) (P.d j i ≫ f) =
        (functor k A N).map (P.d j i) ≫ groundBalancedDualEquiv k A N I (P.X i) f
      exact groundBalancedDualEquiv_naturality_left k A N I (P.d j i) f)

/-- Actual right coefficient morphisms give the tensor-complex map. -/
def groundBalancedCoefficientComplexMap {N' : ModuleCat.{max uk uA v} Aᵐᵒᵖ}
    (g : N ⟶ N') (P : ChainComplex (ModuleCat.{max uk uA v} A) ℕ) :
    ((functor k A N : ModuleCat.{max uk uA v} A ⥤ ModuleCat.{max uk uA v} k)
        .mapHomologicalComplex (ComplexShape.down ℕ)).obj P ⟶
      ((functor k A N' : ModuleCat.{max uk uA v} A ⥤ ModuleCat.{max uk uA v} k)
        .mapHomologicalComplex (ComplexShape.down ℕ)).obj P :=
  (NatTrans.mapHomologicalComplex (groundCoefficientTransformation k A g)
    (ComplexShape.down ℕ)).app P

/-- The dual-complex isomorphism converts the coefficient tensor map
into actual Hom-coefficient precomposition, with the correct variance. -/
theorem groundBalancedDualComplexIso_naturality_coefficient
    {N' : ModuleCat.{max uk uA v} Aᵐᵒᵖ} (g : N ⟶ N')
    (P : ChainComplex (ModuleCat.{max uk uA v} A) ℕ) :
    HomologicalComplex.linearDualTargetMap k (ModuleCat.{max uk uA v} A)
        (rightCoefficientHom k A N' I) (ComplexShape.down ℕ)
        (rightCoefficientHomPrecomp k A g I) P ≫
      (groundBalancedDualComplexIso k A N I P).hom =
    (groundBalancedDualComplexIso k A N' I P).hom ≫
      HomologicalComplex.linearDualMap k (ModuleCat.{max uk uA v} k) I (ComplexShape.down ℕ)
        (groundBalancedCoefficientComplexMap k A N g P) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  ext f
  apply ModuleCat.hom_ext
  apply TensorProduct.Balanced.hom_ext
  intro m x
  change (groundBalancedDualEquiv k A N I (P.X n)
      (f ≫ rightCoefficientHomPrecomp k A g I)).hom
      (TensorProduct.Balanced.mk k A N (P.X n) m x) =
    (groundBalancedDualEquiv k A N' I (P.X n) f).hom
      ((groundCoefficientComponent k A g (P.X n)).hom
        (TensorProduct.Balanced.mk k A N (P.X n) m x))
  rw [groundBalancedDualEquiv_mk, groundCoefficientComponent_mk,
    groundBalancedDualEquiv_mk, rightCoefficientHomPrecomp_apply]

/-- Ground target maps are ordinary postcomposition on the tensor-dual
side and on the algebra Hom-coefficient side. -/
theorem groundBalancedDualComplexIso_naturality_target
    {I' : ModuleCat.{max uk uA v} k} (h : I ⟶ I')
    (P : ChainComplex (ModuleCat.{max uk uA v} A) ℕ) :
    HomologicalComplex.linearDualTargetMap k (ModuleCat.{max uk uA v} A)
        (rightCoefficientHom k A N I) (ComplexShape.down ℕ)
        (rightCoefficientHomPostcomp k A N h) P ≫
      (groundBalancedDualComplexIso k A N I' P).hom =
    (groundBalancedDualComplexIso k A N I P).hom ≫
      HomologicalComplex.linearDualTargetMap k (ModuleCat.{max uk uA v} k) I
        (ComplexShape.down ℕ) h
          (((functor k A N : ModuleCat.{max uk uA v} A ⥤ ModuleCat.{max uk uA v} k)
            .mapHomologicalComplex (ComplexShape.down ℕ)).obj P) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  ext f
  apply ModuleCat.hom_ext
  apply TensorProduct.Balanced.hom_ext
  intro m x
  change (groundBalancedDualEquiv k A N I' (P.X n)
      (f ≫ rightCoefficientHomPostcomp k A N h)).hom
      (TensorProduct.Balanced.mk k A N (P.X n) m x) =
    h.hom ((groundBalancedDualEquiv k A N I (P.X n) f).hom
      (TensorProduct.Balanced.mk k A N (P.X n) m x))
  rw [groundBalancedDualEquiv_mk, groundBalancedDualEquiv_mk,
    rightCoefficientHomPostcomp_apply]

end ModuleCat.BalancedTensor
