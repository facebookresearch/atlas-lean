/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Ext.PrecompTargetLinear
public import MathlibExtTest.Algebra.Homology.ZModFourGradedMatrixYonedaTests

/-!
# Higher matrix Yoneda actions and nonfaithful source coefficients

For $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$, the original
coordinate unit classes in $\operatorname{Ext}_R^p(k,M)$ compose with the genuine matrix
classes in $\operatorname{Ext}_R^q(M,M)$ by the original matrix-coordinate formulas.
These include nonzero actions in positive total degree and the two vanishing cross terms.

The actual projective-model source coefficient operators retain each of these Yoneda
products. Scalar two still annihilates them and scalar three still fixes them, while
the higher target-linear Yoneda operators retain the noncommuting ordered matrix products.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.ProjectiveResolution CategoryTheory.Abelian.Ext
open MathlibExtTest.ZModFourPeriodic MathlibExtTest.ZModFourNaturalCoefficient
open MathlibExtTest.ZModFourCoefficientIntertwining
open MathlibExtTest.ZModFourSourceTargetMatrixAction MathlibExtTest.ZModFourGradedMatrixYoneda

attribute [local instance] MathlibExtTest.ZModFourPeriodic.residueAlgebra
  MathlibExtTest.ZModFourPeriodic.nativeHasExt

namespace MathlibExtTest.ZModFourMatrixYonedaSourceIntertwining

/-- **The original first higher matrix action.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
Set $c_i^p=(\iota_i)_*u_p$ and $B_{ij}^q=(\iota_i)_*(\pi_j)^*u_q$.
In compatible degrees, the first
off-diagonal Yoneda class sends the second included unit class to the first unit
coordinate in the sum degree.

Source: derived here.
-/
theorem column1_comp_block01 {p q t : ℕ} (h : p + q = t) :
    (column1 p).comp (block01 q) h = column0 t := by
  dsimp [column1, block01, column0]
  rw [yoneda_target_corner_comp, biprod.inr_snd, Ext.mk₀_id_comp,
    MathlibExtTest.ZModFourHigherYoneda.original_unit_product]

/-- **The original reversed higher matrix action.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
Set $c_i^p=(\iota_i)_*u_p$ and $B_{ij}^q=(\iota_i)_*(\pi_j)^*u_q$.
The second off-diagonal Yoneda
class sends the first original unit coordinate to the second in the sum degree.

Source: derived here.
-/
theorem column0_comp_block10 {p q t : ℕ} (h : p + q = t) :
    (column0 p).comp (block10 q) h = column1 t := by
  dsimp [column0, block10, column1]
  rw [yoneda_target_corner_comp, biprod.inl_fst, Ext.mk₀_id_comp,
    MathlibExtTest.ZModFourHigherYoneda.original_unit_product]

/-- **The first higher cross term vanishes.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
Set $c_i^p=(\iota_i)_*u_p$ and $B_{ij}^q=(\iota_i)_*(\pi_j)^*u_q$.
The original first inclusion is killed
by the first off-diagonal class's source projection, so all corresponding products are zero.

Source: derived here.
-/
theorem column0_comp_block01 {p q t : ℕ} (h : p + q = t) :
    (column0 p).comp (block01 q) h = 0 := by
  dsimp [column0, block01]
  rw [yoneda_target_corner_comp, biprod.inl_snd]
  simp only [Ext.mk₀_zero, Ext.zero_comp, Ext.comp_zero]

/-- **The reversed higher cross term vanishes.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
Set $c_i^p=(\iota_i)_*u_p$ and $B_{ij}^q=(\iota_i)_*(\pi_j)^*u_q$.
The original second inclusion is
killed by the second off-diagonal class's source projection in every compatible degree.

Source: derived here.
-/
theorem column1_comp_block10 {p q t : ℕ} (h : p + q = t) :
    (column1 p).comp (block10 q) h = 0 := by
  dsimp [column1, block10]
  rw [yoneda_target_corner_comp, biprod.inr_fst]
  simp only [Ext.mk₀_zero, Ext.zero_comp, Ext.comp_zero]

/-- **The original source operator retains a higher matrix product.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
Set $c_i^p=(\iota_i)_*u_p$ and $B_{ij}^q=(\iota_i)_*(\pi_j)^*u_q$.
For actual
augmented comparison models, a source coefficient $a$ commutes with every right
matrix Yoneda factor of an original coordinate class.

Source: derived here.
-/
theorem sourceRepresentation_column_product (a : (End I)ᵐᵒᵖ)
    {p q t : ℕ} (h : p + q = t) (ξ : Ext.{0} residue twin p) (β : Ext.{0} twin twin q) :
    sourceRepresentation t a (ξ.comp β h) = (sourceRepresentation p a ξ).comp β h :=
  coefficientSourceExtAction_product resolution wideResolution reverseComparison
    forwardComparison a p q t h ξ β

/-- **The nonzero scalar-two coefficient still kills higher matrix products.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
Set $c_i^p=(\iota_i)_*u_p$ and $B_{ij}^q=(\iota_i)_*(\pi_j)^*u_q$.
For the original doubled target, the actual source operator annihilates every compatible
right matrix Yoneda product of a source Ext class.

Source: derived here.
-/
theorem source_two_column_product {p q t : ℕ} (h : p + q = t)
    (ξ : Ext.{0} residue twin p) (β : Ext.{0} twin twin q) :
    sourceRepresentation t (MulOpposite.op (End.of (scalarTransformation 2) : End I))
      (ξ.comp β h) = 0 := by
  rw [sourceRepresentation_two]

/-- **The nonidentity scalar-three coefficient fixes higher matrix products.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
Set $c_i^p=(\iota_i)_*u_p$ and $B_{ij}^q=(\iota_i)_*(\pi_j)^*u_q$.
Every original right matrix Yoneda product is fixed by the actual target-linear source
operator of scalar three.

Source: derived here.
-/
theorem source_three_column_product {p q t : ℕ} (h : p + q = t)
    (ξ : Ext.{0} residue twin p) (β : Ext.{0} twin twin q) :
    sourceRepresentation t (MulOpposite.op (End.of (scalarTransformation 3) : End I))
      (ξ.comp β h) = ξ.comp β h := by
  rw [sourceRepresentation_three]

/-- **The actual higher target-linear matrix operator.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
Set $c_i^p=(\iota_i)_*u_p$ and $B_{ij}^q=(\iota_i)_*(\pi_j)^*u_q$.
Yoneda precomposition by
the original first off-diagonal class sends the second to the nonzero second diagonal
class in the sum degree, with its target-endomorphism linearity retained.

Source: derived here.
-/
theorem higher_matrix_linear_operator {p q t : ℕ} (h : p + q = t) :
    Ext.precompTargetLinear (block01 p) twin h (block10 q) = block11 t :=
  block01_comp_block10 h

example : (column1 1).comp (block01 1) rfl = column0 2 := column1_comp_block01 rfl
example : (column0 1).comp (block10 1) rfl = column1 2 := column0_comp_block10 rfl
example : (column0 1).comp (block01 1) rfl = 0 := column0_comp_block01 rfl
example : (column1 1).comp (block10 1) rfl = 0 := column1_comp_block10 rfl
example : Ext.precompTargetLinear (block01 1) twin rfl (block10 1) = block11 2 :=
  higher_matrix_linear_operator rfl
example : Ext.precompTargetLinear (block01 1) twin rfl (block10 1) ≠ 0 := by
  rw [higher_matrix_linear_operator]
  exact block11_ne_zero 2

end MathlibExtTest.ZModFourMatrixYonedaSourceIntertwining
