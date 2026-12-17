/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Ext.YonedaBiprodProducts
public import MathlibExtTest.Algebra.Homology.ZModFourSourceTargetMatrixActionTests

/-!
# Genuine graded matrix Yoneda classes modulo four

For $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$, the original
unit classes in $\operatorname{Ext}_R^n(k,k)$ give four matrix corner classes in
$\operatorname{Ext}_R^n(M,M)$. Their products have the actual matrix order of Yoneda
composition: the first corner is followed by the second.

The off-diagonal classes square to zero, while their two opposite products are the
different diagonal unit classes in the sum degree. Both diagonal classes and both
off-diagonal classes are nonzero in every degree. Degree zero recovers the original
target endomorphisms, and positive degrees retain the original nonzero periodic classes.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open MathlibExtTest.ZModFourPeriodic MathlibExtTest.ZModFourNaturalCoefficient
open MathlibExtTest.ZModFourSourceTargetMatrixAction
open CategoryTheory.Abelian.Ext

attribute [local instance] MathlibExtTest.ZModFourPeriodic.residueAlgebra
  MathlibExtTest.ZModFourPeriodic.nativeHasExt

namespace MathlibExtTest.ZModFourGradedMatrixYoneda

/-- **The first diagonal unit corner.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
The original degree-$n$ Ext unit over
$\mathbb Z/4\mathbb Z$ is read and included through the first summand of $k\oplus k$.

Source: derived here.
-/
def block00 (n : ℕ) : Ext.{0} twin twin n :=
  ((Ext.mk₀ biprod.fst).comp (allDegreeClass n 1) (zero_add n)).comp
    (Ext.mk₀ biprod.inl) (add_zero n)

/-- **The second diagonal unit corner.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
The original degree-$n$ Ext unit is read
and included through the second summand of $k\oplus k$.

Source: derived here.
-/
def block11 (n : ℕ) : Ext.{0} twin twin n :=
  ((Ext.mk₀ biprod.snd).comp (allDegreeClass n 1) (zero_add n)).comp
    (Ext.mk₀ biprod.inr) (add_zero n)

/-- **The first off-diagonal unit corner.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
The original degree-$n$ Ext unit reads
the second summand and is included in the first summand of $k\oplus k$.

Source: derived here.
-/
def block01 (n : ℕ) : Ext.{0} twin twin n :=
  ((Ext.mk₀ biprod.snd).comp (allDegreeClass n 1) (zero_add n)).comp
    (Ext.mk₀ biprod.inl) (add_zero n)

/-- **The second off-diagonal unit corner.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
The original degree-$n$ Ext unit reads
the first summand and is included in the second summand of $k\oplus k$.

Source: derived here.
-/
def block10 (n : ℕ) : Ext.{0} twin twin n :=
  ((Ext.mk₀ biprod.fst).comp (allDegreeClass n 1) (zero_add n)).comp
    (Ext.mk₀ biprod.inr) (add_zero n)

/-- **The first diagonal reader.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
The first source inclusion and target projection
read the original Ext unit from the first diagonal matrix corner in every degree.

Source: derived here.
-/
theorem block00_read (n : ℕ) :
    (Ext.mk₀ biprod.inl).comp ((block00 n).comp (Ext.mk₀ biprod.fst) (add_zero n))
      (zero_add n) = allDegreeClass n 1 := by
  dsimp [block00]
  rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, biprod.inl_fst,
    Ext.comp_mk₀_id, Ext.mk₀_comp_mk₀_assoc, biprod.inl_fst, Ext.mk₀_id_comp]

/-- **The second diagonal reader.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
The second source inclusion and target projection
read the original nonzero Ext unit from the second diagonal corner in every degree.

Source: derived here.
-/
theorem block11_read (n : ℕ) :
    (Ext.mk₀ biprod.inr).comp ((block11 n).comp (Ext.mk₀ biprod.snd) (add_zero n))
      (zero_add n) = allDegreeClass n 1 := by
  dsimp [block11]
  rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, biprod.inr_snd,
    Ext.comp_mk₀_id, Ext.mk₀_comp_mk₀_assoc, biprod.inr_snd, Ext.mk₀_id_comp]

/-- **The first off-diagonal reader.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
The second source inclusion and first target
projection read the original Ext unit from the first off-diagonal corner in every degree.

Source: derived here.
-/
theorem block01_read (n : ℕ) :
    (Ext.mk₀ biprod.inr).comp ((block01 n).comp (Ext.mk₀ biprod.fst) (add_zero n))
      (zero_add n) = allDegreeClass n 1 := by
  dsimp [block01]
  rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, biprod.inl_fst,
    Ext.comp_mk₀_id, Ext.mk₀_comp_mk₀_assoc, biprod.inr_snd, Ext.mk₀_id_comp]

/-- **The second off-diagonal reader.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
The first source inclusion and second target
projection read the original Ext unit from the second off-diagonal corner in every degree.

Source: derived here.
-/
theorem block10_read (n : ℕ) :
    (Ext.mk₀ biprod.inl).comp ((block10 n).comp (Ext.mk₀ biprod.snd) (add_zero n))
      (zero_add n) = allDegreeClass n 1 := by
  dsimp [block10]
  rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, biprod.inr_snd,
    Ext.comp_mk₀_id, Ext.mk₀_comp_mk₀_assoc, biprod.inl_fst, Ext.mk₀_id_comp]

/-- **The first corner kills the second diagonal class.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
The original first
target projection kills the second inclusion, so this cross-coordinate read is zero
in every Ext degree.

Source: derived here.
-/
theorem block11_first_corner_zero (n : ℕ) :
    (Ext.mk₀ biprod.inl).comp ((block11 n).comp (Ext.mk₀ biprod.fst) (add_zero n))
      (zero_add n) = 0 := by
  dsimp [block11]
  simp only [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
    biprod.inr_fst, Ext.mk₀_zero, Ext.comp_zero]

/-- **The two original diagonal classes differ.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
The first corner reads the
nonzero original unit from the first diagonal class and kills the second in every degree.

Source: derived here.
-/
theorem block00_ne_block11 (n : ℕ) : block00 n ≠ block11 n := by
  intro h
  have hr := congrArg (fun ξ : Ext.{0} twin twin n =>
    (Ext.mk₀ biprod.inl).comp (ξ.comp (Ext.mk₀ biprod.fst) (add_zero n)) (zero_add n)) h
  rw [block00_read, block11_first_corner_zero] at hr
  exact allDegreeClass_one_ne_zero n hr

/-- **The first diagonal corner is nonzero.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
Its original source/target reader
returns the actual nonzero unit class in every Ext degree.

Source: derived here.
-/
theorem block00_ne_zero (n : ℕ) : block00 n ≠ 0 := by
  intro h
  have hr := congrArg (fun ξ : Ext.{0} twin twin n =>
    (Ext.mk₀ biprod.inl).comp (ξ.comp (Ext.mk₀ biprod.fst) (add_zero n)) (zero_add n)) h
  rw [block00_read, Ext.zero_comp, Ext.comp_zero] at hr
  exact allDegreeClass_one_ne_zero n hr

/-- **The second diagonal corner is nonzero.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
Its original source and target
coordinates read the nonzero unit in every degree, including all positive degrees.

Source: derived here.
-/
theorem block11_ne_zero (n : ℕ) : block11 n ≠ 0 := by
  intro h
  have hr := congrArg (fun ξ : Ext.{0} twin twin n =>
    (Ext.mk₀ biprod.inr).comp (ξ.comp (Ext.mk₀ biprod.snd) (add_zero n)) (zero_add n)) h
  rw [block11_read, Ext.zero_comp, Ext.comp_zero] at hr
  exact allDegreeClass_one_ne_zero n hr

/-- **The first off-diagonal corner is nonzero.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
Its actual cross-coordinate
reader returns the original nonzero periodic Ext unit in every degree.

Source: derived here.
-/
theorem block01_ne_zero (n : ℕ) : block01 n ≠ 0 := by
  intro h
  have hr := congrArg (fun ξ : Ext.{0} twin twin n =>
    (Ext.mk₀ biprod.inr).comp (ξ.comp (Ext.mk₀ biprod.fst) (add_zero n)) (zero_add n)) h
  rw [block01_read, Ext.zero_comp, Ext.comp_zero] at hr
  exact allDegreeClass_one_ne_zero n hr

/-- **The second off-diagonal corner is nonzero.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
Its actual cross-coordinate
reader returns the original nonzero Ext unit in every degree.

Source: derived here.
-/
theorem block10_ne_zero (n : ℕ) : block10 n ≠ 0 := by
  intro h
  have hr := congrArg (fun ξ : Ext.{0} twin twin n =>
    (Ext.mk₀ biprod.inl).comp (ξ.comp (Ext.mk₀ biprod.snd) (add_zero n)) (zero_add n)) h
  rw [block10_read, Ext.zero_comp, Ext.comp_zero] at hr
  exact allDegreeClass_one_ne_zero n hr

/-- **The first ordered off-diagonal product.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
Composing the first corner of degree
$p$ followed by the second of degree $q$ gives the second diagonal unit in degree $p+q$.

Source: derived here.
-/
theorem block01_comp_block10 {p q t : ℕ} (h : p + q = t) :
    (block01 p).comp (block10 q) h = block11 t := by
  dsimp [block01, block10, block11]
  rw [yoneda_corner_comp_id _ _ _ _ biprod.inl_fst,
    MathlibExtTest.ZModFourHigherYoneda.original_unit_product]

/-- **The reversed off-diagonal product.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
Composing the second corner followed by
the first gives the first diagonal unit in the sum degree.

Source: derived here.
-/
theorem block10_comp_block01 {p q t : ℕ} (h : p + q = t) :
    (block10 p).comp (block01 q) h = block00 t := by
  dsimp [block10, block01, block00]
  rw [yoneda_corner_comp_id _ _ _ _ biprod.inr_snd,
    MathlibExtTest.ZModFourHigherYoneda.original_unit_product]

/-- **The ordered positive products differ.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
In every compatible pair of degrees,
the two ordered off-diagonal Yoneda products are the distinct original diagonal classes.

Source: derived here.
-/
theorem ordered_block_products_ne {p q t : ℕ} (h : p + q = t) :
    (block01 p).comp (block10 q) h ≠ (block10 p).comp (block01 q) h := by
  rw [block01_comp_block10, block10_comp_block01]
  exact (block00_ne_block11 t).symm

/-- **The first off-diagonal square is zero.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
Its original middle inclusion and
projection have zero composite, so every pair of its graded corners has zero product.

Source: derived here.
-/
theorem block01_comp_block01 {p q t : ℕ} (h : p + q = t) :
    (block01 p).comp (block01 q) h = 0 :=
  yoneda_corner_comp_zero _ _ _ _ biprod.inl_snd _ _ h

/-- **The second off-diagonal square is zero.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
The original middle projection
kills its inclusion, so all corresponding graded Yoneda products vanish.

Source: derived here.
-/
theorem block10_comp_block10 {p q t : ℕ} (h : p + q = t) :
    (block10 p).comp (block10 q) h = 0 :=
  yoneda_corner_comp_zero _ _ _ _ biprod.inr_fst _ _ h

/-- **The first zero-degree corner is the actual matrix.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
Its original Ext class
equals the degree-zero class of $E_{01}=\iota_0\pi_1$ on the doubled residue module.

Source: derived here.
-/
theorem block01_zero : block01 0 = Ext.mk₀ E01.asHom := by
  change ((Ext.mk₀ biprod.snd).comp (Ext.mk₀ (coefficient 1)) (zero_add 0)).comp
    (Ext.mk₀ biprod.inl) (add_zero 0) = Ext.mk₀ (biprod.snd ≫ biprod.inl)
  rw [coefficient_one, Ext.comp_mk₀_id, Ext.mk₀_comp_mk₀]

/-- **The second zero-degree corner is the actual matrix.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
Its original Ext class
equals the degree-zero class of $E_{10}=\iota_1\pi_0$.

Source: derived here.
-/
theorem block10_zero : block10 0 = Ext.mk₀ E10.asHom := by
  change ((Ext.mk₀ biprod.fst).comp (Ext.mk₀ (coefficient 1)) (zero_add 0)).comp
    (Ext.mk₀ biprod.inr) (add_zero 0) = Ext.mk₀ (biprod.fst ≫ biprod.inr)
  rw [coefficient_one, Ext.comp_mk₀_id, Ext.mk₀_comp_mk₀]

/-- **The degree-zero Yoneda action is the original target action.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
The first
matrix corner sends the original second coordinate class to the first in every degree.

Source: derived here.
-/
theorem column1_comp_block01_zero (n : ℕ) :
    (column1 n).comp (block01 0) (add_zero n) = column0 n := by
  rw [block01_zero]
  exact E01_column1 n

/-- **The reversed degree-zero action is also retained.**
Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$ and $M=k\oplus k$.
Write $u_n\in\operatorname{Ext}_R^n(k,k)$ for the original computed unit class.
The second matrix corner
sends the original first coordinate class to the second in every Ext degree.

Source: derived here.
-/
theorem column0_comp_block10_zero (n : ℕ) :
    (column0 n).comp (block10 0) (add_zero n) = column1 n := by
  rw [block10_zero]
  exact E10_column0 n

example : block01 1 ≠ 0 := block01_ne_zero 1
example : block10 1 ≠ 0 := block10_ne_zero 1
example : (block01 1).comp (block10 1) rfl = block11 2 := block01_comp_block10 rfl
example : (block10 1).comp (block01 1) rfl = block00 2 := block10_comp_block01 rfl
example : (block01 1).comp (block01 1) rfl = 0 := block01_comp_block01 rfl
example : (block10 1).comp (block10 1) rfl = 0 := block10_comp_block10 rfl
example : block00 2 ≠ 0 := block00_ne_zero 2
example : block11 2 ≠ 0 := block11_ne_zero 2
example : (block01 1).comp (block10 1) rfl ≠ (block10 1).comp (block01 1) rfl :=
  ordered_block_products_ne rfl

end MathlibExtTest.ZModFourGradedMatrixYoneda
