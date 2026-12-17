/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.CoefficientSourceExtTargetLinear
public import MathlibExtTest.Algebra.Homology.ZModFourCoefficientIntertwiningTests
public import MathlibExtTest.Algebra.Homology.ZModFourHigherYonedaTests

/-!
# Noncommuting target matrices and commuting source coefficients modulo four

Put $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$. The original
unit classes in $\operatorname{Ext}_R^n(k,k)$ give two nonzero coordinate classes in
$\operatorname{Ext}_R^n(k,M)$. The actual endomorphisms $E_{01}$ and $E_{10}$ of $M$
exchange these classes in opposite directions and annihilate the other coordinate.

Their two products act differently in every degree. The original projective-model
coefficient action is linear over this noncommutative target ring: the nonzero scalar-two
coefficient acts by zero, while the nonidentity scalar-three coefficient acts by identity.
The comparison maps, target injections and projections are all the original given maps.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.ProjectiveResolution
open MathlibExtTest.ZModFourPeriodic MathlibExtTest.ZModFourNaturalCoefficient
open MathlibExtTest.ZModFourCoefficientIntertwining

attribute [local instance] MathlibExtTest.ZModFourPeriodic.residueAlgebra
  MathlibExtTest.ZModFourPeriodic.nativeHasExt

namespace MathlibExtTest.ZModFourSourceTargetMatrixAction

/-- **The original doubled target.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
Use $E_{ij}=\iota_i\pi_j$ for the original target endomorphisms.
For $R=\mathbb Z/4\mathbb Z$ and
$k=\mathbb Z/2\mathbb Z$, use the existing binary biproduct $M=k\oplus k$.

Source: derived here.
-/
abbrev twin : ModuleCat.{0} R := residue ⊞ residue

/-- **The first original coordinate class.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
Use $E_{ij}=\iota_i\pi_j$ for the original target endomorphisms.
The unit class of
$\operatorname{Ext}_R^n(k,k)$ maps along the first inclusion to a class in
$\operatorname{Ext}_R^n(k,k\oplus k)$.

Source: derived here.
-/
def column0 (n : ℕ) : Ext.{0} residue twin n :=
  (allDegreeClass n 1).comp (Ext.mk₀ biprod.inl) (add_zero n)

/-- **The second original coordinate class.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
Use $E_{ij}=\iota_i\pi_j$ for the original target endomorphisms.
The original unit class maps along
the second inclusion of $k\oplus k$ to a class in $\operatorname{Ext}_R^n(k,k\oplus k)$.

Source: derived here.
-/
def column1 (n : ℕ) : Ext.{0} residue twin n :=
  (allDegreeClass n 1).comp (Ext.mk₀ biprod.inr) (add_zero n)

/-- **The first original projection reads the first class.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
Use $E_{ij}=\iota_i\pi_j$ for the original target endomorphisms.
For every degree,
the first coordinate of the included unit class is the original nonzero Ext unit.

Source: derived here.
-/
theorem column0_fst (n : ℕ) :
    (column0 n).comp (Ext.mk₀ biprod.fst) (add_zero n) = allDegreeClass n 1 := by
  dsimp [column0]
  rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, biprod.inl_fst,
    Ext.comp_mk₀_id]

/-- **The second original projection kills the first class.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
Use $E_{ij}=\iota_i\pi_j$ for the original target endomorphisms.
For every degree,
the second coordinate of the original first included unit class is zero.

Source: derived here.
-/
theorem column0_snd (n : ℕ) :
    (column0 n).comp (Ext.mk₀ biprod.snd) (add_zero n) = 0 := by
  dsimp [column0]
  rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, biprod.inl_snd,
    Ext.mk₀_zero, Ext.comp_zero]

/-- **The first original projection kills the second class.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
Use $E_{ij}=\iota_i\pi_j$ for the original target endomorphisms.
The first coordinate
of the unit class included in the second summand is zero in every Ext degree.

Source: derived here.
-/
theorem column1_fst (n : ℕ) :
    (column1 n).comp (Ext.mk₀ biprod.fst) (add_zero n) = 0 := by
  dsimp [column1]
  rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, biprod.inr_fst,
    Ext.mk₀_zero, Ext.comp_zero]

/-- **The second original projection reads the second class.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
Use $E_{ij}=\iota_i\pi_j$ for the original target endomorphisms.
The second
coordinate of the second included unit class is the original unit in every degree.

Source: derived here.
-/
theorem column1_snd (n : ℕ) :
    (column1 n).comp (Ext.mk₀ biprod.snd) (add_zero n) = allDegreeClass n 1 := by
  dsimp [column1]
  rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, biprod.inr_snd,
    Ext.comp_mk₀_id]

/-- **The first original coordinate class is nonzero.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
Use $E_{ij}=\iota_i\pi_j$ for the original target endomorphisms.
Projection to its original
unit proves nonvanishing in every Ext degree, including all positive degrees.

Source: derived here.
-/
theorem column0_ne_zero (n : ℕ) : column0 n ≠ 0 := by
  intro h
  have hp := congrArg (fun ξ : Ext.{0} residue twin n =>
    ξ.comp (Ext.mk₀ biprod.fst) (add_zero n)) h
  rw [column0_fst, Ext.zero_comp] at hp
  exact allDegreeClass_one_ne_zero n hp

/-- **The second original coordinate class is nonzero.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
Use $E_{ij}=\iota_i\pi_j$ for the original target endomorphisms.
Its original second
projection reads the nonzero unit class in every Ext degree.

Source: derived here.
-/
theorem column1_ne_zero (n : ℕ) : column1 n ≠ 0 := by
  intro h
  have hp := congrArg (fun ξ : Ext.{0} residue twin n =>
    ξ.comp (Ext.mk₀ biprod.snd) (add_zero n)) h
  rw [column1_snd, Ext.zero_comp] at hp
  exact allDegreeClass_one_ne_zero n hp

/-- **The first actual off-diagonal matrix.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
Use $E_{ij}=\iota_i\pi_j$ for the original target endomorphisms.
On $M=k\oplus k$, the endomorphism
$E_{01}=\iota_0\pi_1$ reads the second coordinate and includes it in the first.

Source: derived here.
-/
def E01 : End twin := End.of ((biprod.snd : twin ⟶ residue) ≫ biprod.inl)

/-- **The second actual off-diagonal matrix.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
Use $E_{ij}=\iota_i\pi_j$ for the original target endomorphisms.
On $M=k\oplus k$, the endomorphism
$E_{10}=\iota_1\pi_0$ reads the first coordinate and includes it in the second.

Source: derived here.
-/
def E10 : End twin := End.of ((biprod.fst : twin ⟶ residue) ≫ biprod.inr)

/-- **The first off-diagonal action.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
Use $E_{ij}=\iota_i\pi_j$ for the original target endomorphisms.
The original target matrix $E_{01}$ sends
the second included unit class to the first in every Ext degree.

Source: derived here.
-/
theorem E01_column1 (n : ℕ) : E01 • column1 n = column0 n := by
  rw [Ext.smul_end_def]
  change ((allDegreeClass n 1).comp (Ext.mk₀ biprod.inr) (add_zero n)).comp
    (Ext.mk₀ (biprod.snd ≫ biprod.inl)) (add_zero n) =
    (allDegreeClass n 1).comp (Ext.mk₀ biprod.inl) (add_zero n)
  rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
  simp only [biprod.inr_snd_assoc, id_comp]

/-- **The first off-diagonal annihilation.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
Use $E_{ij}=\iota_i\pi_j$ for the original target endomorphisms.
The original target matrix $E_{01}$
kills the first included unit class in every Ext degree.

Source: derived here.
-/
theorem E01_column0 (n : ℕ) : E01 • column0 n = 0 := by
  rw [Ext.smul_end_def]
  change ((allDegreeClass n 1).comp (Ext.mk₀ biprod.inl) (add_zero n)).comp
    (Ext.mk₀ (biprod.snd ≫ biprod.inl)) (add_zero n) = 0
  rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
  simp only [biprod.inl_snd_assoc, zero_comp, Ext.mk₀_zero, Ext.comp_zero]

/-- **The second off-diagonal action.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
Use $E_{ij}=\iota_i\pi_j$ for the original target endomorphisms.
The original target matrix $E_{10}$ sends
the first included unit class to the second in every Ext degree.

Source: derived here.
-/
theorem E10_column0 (n : ℕ) : E10 • column0 n = column1 n := by
  rw [Ext.smul_end_def]
  change ((allDegreeClass n 1).comp (Ext.mk₀ biprod.inl) (add_zero n)).comp
    (Ext.mk₀ (biprod.fst ≫ biprod.inr)) (add_zero n) =
    (allDegreeClass n 1).comp (Ext.mk₀ biprod.inr) (add_zero n)
  rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
  simp only [biprod.inl_fst_assoc, id_comp]

/-- **The second off-diagonal annihilation.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
Use $E_{ij}=\iota_i\pi_j$ for the original target endomorphisms.
The original target matrix $E_{10}$
kills the second included unit class in every Ext degree.

Source: derived here.
-/
theorem E10_column1 (n : ℕ) : E10 • column1 n = 0 := by
  rw [Ext.smul_end_def]
  change ((allDegreeClass n 1).comp (Ext.mk₀ biprod.inr) (add_zero n)).comp
    (Ext.mk₀ (biprod.fst ≫ biprod.inr)) (add_zero n) = 0
  rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
  simp only [biprod.inr_fst_assoc, zero_comp, Ext.mk₀_zero, Ext.comp_zero]

/-- **The two matrix products are detected on Ext.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
Use $E_{ij}=\iota_i\pi_j$ for the original target endomorphisms.
On the original first
coordinate unit class, $E_{01}E_{10}$ acts by identity in every degree.

Source: derived here.
-/
theorem matrix_product_column0 (n : ℕ) : (E01 * E10) • column0 n = column0 n := by
  rw [mul_smul, E10_column0, E01_column1]

/-- **The reversed matrix product is zero on the same class.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
Use $E_{ij}=\iota_i\pi_j$ for the original target endomorphisms.
In every Ext degree,
$E_{10}E_{01}$ kills the original first coordinate unit class.

Source: derived here.
-/
theorem reversed_matrix_product_column0 (n : ℕ) : (E10 * E01) • column0 n = 0 := by
  rw [mul_smul, E01_column0, smul_zero]

/-- **The actual target matrices do not commute.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
Use $E_{ij}=\iota_i\pi_j$ for the original target endomorphisms.
Their different actions on the
original nonzero Ext unit coordinate distinguish both products.

Source: derived here.
-/
theorem matrix_products_ne : E01 * E10 ≠ E10 * E01 := by
  intro h
  have hv := congrArg (fun b : End twin => b • column0 1) h
  rw [matrix_product_column0, reversed_matrix_product_column0] at hv
  exact column0_ne_zero 1 hv

/-- **The actual source representation on the doubled target.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
Use $E_{ij}=\iota_i\pi_j$ for the original target endomorphisms.
The original periodic
resolution and its given rank-two comparison maps define a coefficient source ring
representation on Ext that is linear over the actual target matrix ring.

Source: derived here.
-/
abbrev sourceRepresentation (n : ℕ) :
    (End I)ᵐᵒᵖ →+* Module.End (End twin) (Ext.{0} residue twin n) :=
  coefficientSourceExtTargetLinearRingHom resolution wideResolution
    reverseComparison forwardComparison twin n

/-- **The nonzero scalar-two coefficient acts by zero.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
Use $E_{ij}=\iota_i\pi_j$ for the original target endomorphisms.
On the doubled residue
target and in every Ext degree, the original target-linear source representation
sends scalar two to the zero operator.

Source: derived here.
-/
theorem sourceRepresentation_two (n : ℕ) :
    sourceRepresentation n (MulOpposite.op (End.of (scalarTransformation 2) : End I)) = 0 := by
  ext ξ
  change coefficientSourceExtAction resolution wideResolution reverseComparison
    forwardComparison twin n (MulOpposite.op (End.of (scalarTransformation 2) : End I)) ξ = 0
  rw [coefficientSourceExtAction_apply, scalarTransformation_residue, reduction_two,
    coefficient_zero, Ext.mk₀_zero, Ext.zero_comp]

/-- **The nonidentity scalar-three coefficient acts by identity.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
Use $E_{ij}=\iota_i\pi_j$ for the original target endomorphisms.
On the original
doubled target in every Ext degree, scalar three gives the identity target-linear
source operator.

Source: derived here.
-/
theorem sourceRepresentation_three (n : ℕ) :
    sourceRepresentation n (MulOpposite.op (End.of (scalarTransformation 3) : End I)) = 1 := by
  ext ξ
  change coefficientSourceExtAction resolution wideResolution reverseComparison
    forwardComparison twin n (MulOpposite.op (End.of (scalarTransformation 3) : End I)) ξ = ξ
  rw [coefficientSourceExtAction_apply, scalarTransformation_residue,
    show reduction (3 : R) = 1 from by decide, coefficient_one, Ext.mk₀_id_comp]

example (n : ℕ) : column0 (n + 1) ≠ 0 := column0_ne_zero (n + 1)
example (n : ℕ) : column1 (n + 1) ≠ 0 := column1_ne_zero (n + 1)
example : E01 * E10 ≠ E10 * E01 := matrix_products_ne
example (n : ℕ) : (E01 * E10) • column0 (n + 1) = column0 (n + 1) :=
  matrix_product_column0 (n + 1)
example (n : ℕ) : (E10 * E01) • column0 (n + 1) = 0 :=
  reversed_matrix_product_column0 (n + 1)
example (n : ℕ) :
    sourceRepresentation n (MulOpposite.op (End.of (scalarTransformation 2) : End I)) = 0 :=
  sourceRepresentation_two n
example (n : ℕ) :
    sourceRepresentation n (MulOpposite.op (End.of (scalarTransformation 3) : End I)) = 1 :=
  sourceRepresentation_three n

end MathlibExtTest.ZModFourSourceTargetMatrixAction
