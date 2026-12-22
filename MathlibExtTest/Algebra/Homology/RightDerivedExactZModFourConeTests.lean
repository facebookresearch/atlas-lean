/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusExactConeModels
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusExactMaps
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# A finite ZMod 4 cone with a nonidentity coefficient square

The original cone of multiplication by two on the degree-zero single complex
has terms only in degrees minus one and zero, and its differential retains
multiplication by two. The coefficient square acts by two on the upper single
complex and by zero on the lower one. Its cone map is nonzero, square-zero,
and neither monic nor epic. This is a different action from the scalar-two
endomorphism of the entire cone.

The exact forgetful functor computes the native right-derived value through
the original unit without a chosen injective model. The actual cone map and
its square-zero composition are retained by that comparison. No assertion
that a zero homology map is a zero derived morphism is made.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex.RightDerivedExactZModFour
/-- **Category of integer modules.**

Work with integer modules in universe \(0\).

\[
C=\mathrm{Mod}_{\mathbb Z}.
\]

Source: derived here.
-/
abbrev C := ModuleCat.{0} ℤ

/-- **Residue module modulo four.**

In \(C=\mathrm{Mod}_{\mathbb Z}\), use the standard integer action on the residue ring \(\mathbb
Z/4\mathbb Z\).

\[
M=\mathbb Z/4\mathbb Z\quad\text{as an integer module}.
\]

Source: derived here.
-/
abbrev coefficientModule : C := ModuleCat.of ℤ (ZMod 4)

/-- **Single complex of the residue module.**

Let \(C=\mathrm{Mod}_{\mathbb Z}\), \(M=\mathbb Z/4\mathbb Z\), \(P=M[0]\), and \(a=2\,1_P\).
Write \(K=\operatorname{Cone}(a)\). The arrow endomorphism \(\theta=(2\,1_P,0)\) induces the
strict cochain map \(\psi=\operatorname{Cone}(\theta):K\to K\).

\[
P^0=M,\qquad P^n=0\quad(n\ne0).
\]

Source: derived here.
-/
def singleComplex : CochainComplex C ℤ :=
  (HomologicalComplex.single C (.up ℤ) (0 : ℤ)).obj coefficientModule

/-- **Bounded single complex.**

Let \(C=\mathrm{Mod}_{\mathbb Z}\), \(M=\mathbb Z/4\mathbb Z\), \(P=M[0]\), and \(a=2\,1_P\).
Write \(K=\operatorname{Cone}(a)\). The arrow endomorphism \(\theta=(2\,1_P,0)\) induces the
strict cochain map \(\psi=\operatorname{Cone}(\theta):K\to K\).

\[
P=M[0]\in\mathrm{Ch}^+(C),\qquad P^n=0\quad(n<0).
\]

Source: derived here.
-/
def singlePlus : CochainComplex.Plus C :=
  ⟨singleComplex, ⟨0, by
    rw [CochainComplex.isStrictlyGE_iff]
    intro n hn
    exact HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 coefficientModule n
      (by omega)⟩⟩

/-- **Four annihilates the residue-module identity.**

Let \(C=\mathrm{Mod}_{\mathbb Z}\), \(M=\mathbb Z/4\mathbb Z\), \(P=M[0]\), and \(a=2\,1_P\).
Write \(K=\operatorname{Cone}(a)\). The arrow endomorphism \(\theta=(2\,1_P,0)\) induces the
strict cochain map \(\psi=\operatorname{Cone}(\theta):K\to K\).

\[
4\,1_M=0.
\]

Source: derived here.
-/
theorem coefficientModule_four_id_zero : (4 : ℤ) • 𝟙 coefficientModule = 0 := by
  apply ModuleCat.hom_ext
  ext x
  change (4 : ℤ) • (x : ZMod 4) = 0
  norm_num [zsmul_eq_mul]

/-- **Two acts nontrivially on the residue module.**

Let \(C=\mathrm{Mod}_{\mathbb Z}\), \(M=\mathbb Z/4\mathbb Z\), \(P=M[0]\), and \(a=2\,1_P\).
Write \(K=\operatorname{Cone}(a)\). The arrow endomorphism \(\theta=(2\,1_P,0)\) induces the
strict cochain map \(\psi=\operatorname{Cone}(\theta):K\to K\).

\[
2\,1_M\ne0.
\]

Source: derived here.
-/
theorem coefficientModule_two_id_ne_zero : (2 : ℤ) • 𝟙 coefficientModule ≠ 0 := by
  intro h
  have hh := congrArg (fun f : coefficientModule ⟶ coefficientModule =>
    f.hom (1 : ZMod 4)) h
  change (2 : ℤ) • (1 : ZMod 4) = 0 at hh
  norm_num [zsmul_eq_mul] at hh

/-- **Four annihilates the single-complex identity.**

Let \(C=\mathrm{Mod}_{\mathbb Z}\), \(M=\mathbb Z/4\mathbb Z\), \(P=M[0]\), and \(a=2\,1_P\).
Write \(K=\operatorname{Cone}(a)\). The arrow endomorphism \(\theta=(2\,1_P,0)\) induces the
strict cochain map \(\psi=\operatorname{Cone}(\theta):K\to K\).

\[
4\,1_P=0\quad\text{in }\mathrm{Ch}^+(C).
\]

Source: derived here.
-/
theorem singlePlus_four_id_zero : (4 : ℤ) • 𝟙 singlePlus = 0 := by
  apply ObjectProperty.hom_ext
  have h := congrArg (fun f : coefficientModule ⟶ coefficientModule =>
    (HomologicalComplex.single C (.up ℤ) (0 : ℤ)).map f)
    coefficientModule_four_id_zero
  simpa only [Functor.map_zsmul, Functor.map_id, Functor.map_zero] using h

/-- **Multiplication by two has zero square.**

Let \(C=\mathrm{Mod}_{\mathbb Z}\), \(M=\mathbb Z/4\mathbb Z\), \(P=M[0]\), and \(a=2\,1_P\).
Write \(K=\operatorname{Cone}(a)\). The arrow endomorphism \(\theta=(2\,1_P,0)\) induces the
strict cochain map \(\psi=\operatorname{Cone}(\theta):K\to K\).

\[
(2\,1_P)\circ(2\,1_P)=0.
\]

Source: derived here.
-/
theorem singlePlus_two_comp_two_zero :
    ((2 : ℤ) • 𝟙 singlePlus) ≫ ((2 : ℤ) • 𝟙 singlePlus) = 0 := by
  calc
    _ = (4 : ℤ) • 𝟙 singlePlus := by
      simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul,
        Category.id_comp, smul_smul]
      norm_num
    _ = 0 := singlePlus_four_id_zero

/-- **Multiplication-by-two complex arrow.**

Let \(C=\mathrm{Mod}_{\mathbb Z}\), \(M=\mathbb Z/4\mathbb Z\), \(P=M[0]\), and \(a=2\,1_P\).
Write \(K=\operatorname{Cone}(a)\). The arrow endomorphism \(\theta=(2\,1_P,0)\) induces the
strict cochain map \(\psi=\operatorname{Cone}(\theta):K\to K\).

\[
a=2\,1_P:P\longrightarrow P.
\]

Source: derived here.
-/
def originalArrow : Arrow (CochainComplex.Plus C) :=
  Arrow.mk ((2 : ℤ) • 𝟙 singlePlus)

/-- **Coefficient square of the original arrow.**

Let \(C=\mathrm{Mod}_{\mathbb Z}\), \(M=\mathbb Z/4\mathbb Z\), \(P=M[0]\), and \(a=2\,1_P\).
Write \(K=\operatorname{Cone}(a)\). The arrow endomorphism \(\theta=(2\,1_P,0)\) induces the
strict cochain map \(\psi=\operatorname{Cone}(\theta):K\to K\).

\[
\theta=(2\,1_P,0):a\to a,\qquad 0\circ a=a\circ(2\,1_P).
\]

Source: derived here.
-/
def coefficientArrow : originalArrow ⟶ originalArrow :=
  Arrow.homMk ((2 : ℤ) • 𝟙 singlePlus) 0 (by
    simp [originalArrow, singlePlus_two_comp_two_zero])

/-- **Upper map of the coefficient square.**

Let \(C=\mathrm{Mod}_{\mathbb Z}\), \(M=\mathbb Z/4\mathbb Z\), \(P=M[0]\), and \(a=2\,1_P\).
Write \(K=\operatorname{Cone}(a)\). The arrow endomorphism \(\theta=(2\,1_P,0)\) induces the
strict cochain map \(\psi=\operatorname{Cone}(\theta):K\to K\).

\[
\theta_{\mathrm{left}}=2\,1_P.
\]

Source: derived here.
-/
@[simp]
theorem coefficientArrow_left : coefficientArrow.left = (2 : ℤ) • 𝟙 singlePlus := rfl

/-- **Lower map of the coefficient square.**

Let \(C=\mathrm{Mod}_{\mathbb Z}\), \(M=\mathbb Z/4\mathbb Z\), \(P=M[0]\), and \(a=2\,1_P\).
Write \(K=\operatorname{Cone}(a)\). The arrow endomorphism \(\theta=(2\,1_P,0)\) induces the
strict cochain map \(\psi=\operatorname{Cone}(\theta):K\to K\).

\[
\theta_{\mathrm{right}}=0.
\]

Source: derived here.
-/
@[simp]
theorem coefficientArrow_right : coefficientArrow.right = 0 := rfl

/-- **Finite cone of multiplication by two.**

Let \(C=\mathrm{Mod}_{\mathbb Z}\), \(M=\mathbb Z/4\mathbb Z\), \(P=M[0]\), and \(a=2\,1_P\).
Write \(K=\operatorname{Cone}(a)\). The arrow endomorphism \(\theta=(2\,1_P,0)\) induces the
strict cochain map \(\psi=\operatorname{Cone}(\theta):K\to K\).

\[
K=\operatorname{Cone}(2\,1_P)\in\mathrm{Ch}^+(C).
\]

Source: derived here.
-/
def originalCone : CochainComplex.Plus C :=
  (CochainComplex.mappingConePlusArrowFunctor C).obj originalArrow

/-- **Strict coefficient map of the cone.**

Let \(C=\mathrm{Mod}_{\mathbb Z}\), \(M=\mathbb Z/4\mathbb Z\), \(P=M[0]\), and \(a=2\,1_P\).
Write \(K=\operatorname{Cone}(a)\). The arrow endomorphism \(\theta=(2\,1_P,0)\) induces the
strict cochain map \(\psi=\operatorname{Cone}(\theta):K\to K\).

\[
\psi=\operatorname{Cone}(\theta):K\longrightarrow K.
\]

Source: derived here.
-/
def coefficient : originalCone ⟶ originalCone :=
  (CochainComplex.mappingConePlusArrowFunctor C).map coefficientArrow

/-- **Support of the original finite cone.**

Let \(C=\mathrm{Mod}_{\mathbb Z}\), \(M=\mathbb Z/4\mathbb Z\), \(P=M[0]\), and \(a=2\,1_P\).
Write \(K=\operatorname{Cone}(a)\). The arrow endomorphism \(\theta=(2\,1_P,0)\) induces the
strict cochain map \(\psi=\operatorname{Cone}(\theta):K\to K\).

\[
n\ne-1,\ n\ne0\quad\Longrightarrow\quad K^n=0.
\]

Source: derived here.
-/
theorem originalCone_term_isZero (n : ℤ) (hn : n ≠ -1) (h0 : n ≠ 0) :
    IsZero (originalCone.obj.X n) := by
  change IsZero ((CochainComplex.mappingCone ((2 : ℤ) • 𝟙 singleComplex)).X n)
  rw [CochainComplex.mappingCone.isZero_X_iff]
  constructor
  · exact HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 coefficientModule (n + 1)
      (by omega)
  · exact HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 coefficientModule n h0

/-- **Original degree-zero residue coordinate.**

Let \(C=\mathrm{Mod}_{\mathbb Z}\), \(M=\mathbb Z/4\mathbb Z\), \(P=M[0]\), and \(a=2\,1_P\).
Write \(K=\operatorname{Cone}(a)\). The arrow endomorphism \(\theta=(2\,1_P,0)\) induces the
strict cochain map \(\psi=\operatorname{Cone}(\theta):K\to K\).

\[
\epsilon:P^0\simeq M.
\]

Source: derived here.
-/
def singleZeroIso : singleComplex.X 0 ≅ coefficientModule :=
  HomologicalComplex.singleObjXSelf (.up ℤ) 0 coefficientModule

/-- **Upper term-coordinate readout.**

Let \(M=\mathbb Z/4\mathbb Z\), \(P=M[0]\), \(K=\operatorname{Cone}(2\,1_P)\), and
\(\psi=\operatorname{Cone}(2\,1_P,0)\). With the native coordinate \(\epsilon:P^0\simeq M\),
define \(U(f)=\epsilon\circ\pi^+\circ f^{-1}\circ i^+\circ\epsilon^{-1}\) and
\(L(f)=\epsilon\circ\pi^-\circ f^0\circ i^-\circ\epsilon^{-1}\). Here \(f^j\) denotes the term map
in degree \(j\), not an inverse.

\[
U(f)=\epsilon\circ\pi^+\circ f^{-1}\circ i^+\circ\epsilon^{-1}:M\to M.
\]

This reads the degree \(-1\) coefficient-module term of a strict cone map; it is not a
homology-class computation.

Source: derived here.
-/
def upperReadout (f : originalCone ⟶ originalCone) : coefficientModule ⟶ coefficientModule :=
  singleZeroIso.inv ≫ homotopyCofiber.inlX originalArrow.hom.hom 0 (-1) (by norm_num) ≫
    f.hom.f (-1) ≫ homotopyCofiber.fstX originalArrow.hom.hom (-1) 0 (by norm_num) ≫
    singleZeroIso.hom

/-- **Lower term-coordinate readout.**

Let \(M=\mathbb Z/4\mathbb Z\), \(P=M[0]\), \(K=\operatorname{Cone}(2\,1_P)\), and
\(\psi=\operatorname{Cone}(2\,1_P,0)\). With the native coordinate \(\epsilon:P^0\simeq M\),
define \(U(f)=\epsilon\circ\pi^+\circ f^{-1}\circ i^+\circ\epsilon^{-1}\) and
\(L(f)=\epsilon\circ\pi^-\circ f^0\circ i^-\circ\epsilon^{-1}\). Here \(f^j\) denotes the term map
in degree \(j\), not an inverse.

\[
L(f)=\epsilon\circ\pi^-\circ f^0\circ i^-\circ\epsilon^{-1}:M\to M.
\]

This reads the degree \(0\) coefficient-module term of a strict cone map; it is not a
homology-class computation.

Source: derived here.
-/
def lowerReadout (f : originalCone ⟶ originalCone) : coefficientModule ⟶ coefficientModule :=
  singleZeroIso.inv ≫ homotopyCofiber.inrX originalArrow.hom.hom 0 ≫ f.hom.f 0 ≫
    homotopyCofiber.sndX originalArrow.hom.hom 0 ≫ singleZeroIso.hom

/-- **Upper coefficient is multiplication by two.**

Let \(M=\mathbb Z/4\mathbb Z\), \(P=M[0]\), \(K=\operatorname{Cone}(2\,1_P)\), and
\(\psi=\operatorname{Cone}(2\,1_P,0)\). With the native coordinate \(\epsilon:P^0\simeq M\),
define \(U(f)=\epsilon\circ\pi^+\circ f^{-1}\circ i^+\circ\epsilon^{-1}\) and
\(L(f)=\epsilon\circ\pi^-\circ f^0\circ i^-\circ\epsilon^{-1}\). Here \(f^j\) denotes the term map
in degree \(j\), not an inverse.

\[
U(\psi)=2\,1_M.
\]

Source: derived here.
-/
theorem upperReadout_coefficient : upperReadout coefficient = (2 : ℤ) • 𝟙 coefficientModule := by
  have h := CochainComplex.mappingConeArrowFunctor_inl_map_fst C
    ((CochainComplex.Plus.ι C).mapArrow.map coefficientArrow) (-1)
  change homotopyCofiber.inlX originalArrow.hom.hom 0 (-1) (by norm_num) ≫
      coefficient.hom.f (-1) ≫
      homotopyCofiber.fstX originalArrow.hom.hom (-1) 0 (by norm_num) =
    (2 : ℤ) • 𝟙 (singleComplex.X 0) at h
  simpa only [upperReadout, Category.assoc, Preadditive.zsmul_comp,
    Preadditive.comp_zsmul, Category.id_comp, Category.comp_id, Iso.inv_hom_id] using
    congrArg (fun f => singleZeroIso.inv ≫ f ≫ singleZeroIso.hom) h

/-- **Lower coefficient vanishes.**

Let \(M=\mathbb Z/4\mathbb Z\), \(P=M[0]\), \(K=\operatorname{Cone}(2\,1_P)\), and
\(\psi=\operatorname{Cone}(2\,1_P,0)\). With the native coordinate \(\epsilon:P^0\simeq M\),
define \(U(f)=\epsilon\circ\pi^+\circ f^{-1}\circ i^+\circ\epsilon^{-1}\) and
\(L(f)=\epsilon\circ\pi^-\circ f^0\circ i^-\circ\epsilon^{-1}\). Here \(f^j\) denotes the term map
in degree \(j\), not an inverse.

\[
L(\psi)=0.
\]

Source: derived here.
-/
theorem lowerReadout_coefficient : lowerReadout coefficient = 0 := by
  have h := CochainComplex.mappingConeArrowFunctor_inr_map_snd C
    ((CochainComplex.Plus.ι C).mapArrow.map coefficientArrow) 0
  change homotopyCofiber.inrX originalArrow.hom.hom 0 ≫ coefficient.hom.f 0 ≫
      homotopyCofiber.sndX originalArrow.hom.hom 0 = 0 at h
  simpa only [lowerReadout, Category.assoc, comp_zero, zero_comp] using
    congrArg (fun f => singleZeroIso.inv ≫ f ≫ singleZeroIso.hom) h

/-- **Upper readout of a zero cone map.**

Let \(M=\mathbb Z/4\mathbb Z\), \(P=M[0]\), \(K=\operatorname{Cone}(2\,1_P)\), and
\(\psi=\operatorname{Cone}(2\,1_P,0)\). With the native coordinate \(\epsilon:P^0\simeq M\),
define \(U(f)=\epsilon\circ\pi^+\circ f^{-1}\circ i^+\circ\epsilon^{-1}\) and
\(L(f)=\epsilon\circ\pi^-\circ f^0\circ i^-\circ\epsilon^{-1}\). Here \(f^j\) denotes the term map
in degree \(j\), not an inverse.

\[
U(0)=0.
\]

Source: derived here.
-/
@[simp]
theorem upperReadout_zero : upperReadout (0 : originalCone ⟶ originalCone) = 0 := by
  simp [upperReadout]

/-- **Image of the residue element one.**

Let \(M=\mathbb Z/4\mathbb Z\), \(P=M[0]\), \(K=\operatorname{Cone}(2\,1_P)\), and
\(\psi=\operatorname{Cone}(2\,1_P,0)\). With the native coordinate \(\epsilon:P^0\simeq M\),
define \(U(f)=\epsilon\circ\pi^+\circ f^{-1}\circ i^+\circ\epsilon^{-1}\) and
\(L(f)=\epsilon\circ\pi^-\circ f^0\circ i^-\circ\epsilon^{-1}\). Here \(f^j\) denotes the term map
in degree \(j\), not an inverse.

\[
U(\psi)(1)=2\quad\text{in }M.
\]

Source: derived here.
-/
theorem upperReadout_one : (upperReadout coefficient).hom (1 : ZMod 4) = 2 := by
  rw [upperReadout_coefficient]
  change (2 : ℤ) • (1 : ZMod 4) = 2
  norm_num [zsmul_eq_mul]

/-- **Killed residue element two.**

Let \(M=\mathbb Z/4\mathbb Z\), \(P=M[0]\), \(K=\operatorname{Cone}(2\,1_P)\), and
\(\psi=\operatorname{Cone}(2\,1_P,0)\). With the native coordinate \(\epsilon:P^0\simeq M\),
define \(U(f)=\epsilon\circ\pi^+\circ f^{-1}\circ i^+\circ\epsilon^{-1}\) and
\(L(f)=\epsilon\circ\pi^-\circ f^0\circ i^-\circ\epsilon^{-1}\). Here \(f^j\) denotes the term map
in degree \(j\), not an inverse.

\[
U(\psi)(2)=0\quad\text{in }M.
\]

Source: derived here.
-/
theorem upperReadout_two : (upperReadout coefficient).hom (2 : ZMod 4) = 0 := by
  rw [upperReadout_coefficient]
  change (2 : ℤ) • (2 : ZMod 4) = 0
  norm_num [zsmul_eq_mul]

/-- **Image of the residue element three.**

Let \(M=\mathbb Z/4\mathbb Z\), \(P=M[0]\), \(K=\operatorname{Cone}(2\,1_P)\), and
\(\psi=\operatorname{Cone}(2\,1_P,0)\). With the native coordinate \(\epsilon:P^0\simeq M\),
define \(U(f)=\epsilon\circ\pi^+\circ f^{-1}\circ i^+\circ\epsilon^{-1}\) and
\(L(f)=\epsilon\circ\pi^-\circ f^0\circ i^-\circ\epsilon^{-1}\). Here \(f^j\) denotes the term map
in degree \(j\), not an inverse.

\[
U(\psi)(3)=2\quad\text{in }M.
\]

Source: derived here.
-/
theorem upperReadout_three : (upperReadout coefficient).hom (3 : ZMod 4) = 2 := by
  rw [upperReadout_coefficient]
  change (2 : ℤ) • (3 : ZMod 4) = 2
  norm_num [zsmul_eq_mul]

/-- **Nonzero killed residue element.**

Let \(C=\mathrm{Mod}_{\mathbb Z}\), \(M=\mathbb Z/4\mathbb Z\), \(P=M[0]\), and \(a=2\,1_P\).
Write \(K=\operatorname{Cone}(a)\). The arrow endomorphism \(\theta=(2\,1_P,0)\) induces the
strict cochain map \(\psi=\operatorname{Cone}(\theta):K\to K\).

\[
2\ne0\quad\text{in }\mathbb Z/4\mathbb Z.
\]

The statement concerns an element of the coefficient module.

Source: derived here.
-/
theorem killed_class_two_ne_zero : (2 : ZMod 4) ≠ 0 := by decide

/-- **Lower image of the residue element one.**

Let \(M=\mathbb Z/4\mathbb Z\), \(P=M[0]\), \(K=\operatorname{Cone}(2\,1_P)\), and
\(\psi=\operatorname{Cone}(2\,1_P,0)\). With the native coordinate \(\epsilon:P^0\simeq M\),
define \(U(f)=\epsilon\circ\pi^+\circ f^{-1}\circ i^+\circ\epsilon^{-1}\) and
\(L(f)=\epsilon\circ\pi^-\circ f^0\circ i^-\circ\epsilon^{-1}\). Here \(f^j\) denotes the term map
in degree \(j\), not an inverse.

\[
L(\psi)(1)=0\quad\text{in }M.
\]

Source: derived here.
-/
theorem lowerReadout_one : (lowerReadout coefficient).hom (1 : ZMod 4) = 0 := by
  rw [lowerReadout_coefficient]
  rfl

/-- **Nonzero strict cone coefficient.**

Let \(M=\mathbb Z/4\mathbb Z\), \(P=M[0]\), \(K=\operatorname{Cone}(2\,1_P)\), and
\(\psi=\operatorname{Cone}(2\,1_P,0)\). With the native coordinate \(\epsilon:P^0\simeq M\),
define \(U(f)=\epsilon\circ\pi^+\circ f^{-1}\circ i^+\circ\epsilon^{-1}\) and
\(L(f)=\epsilon\circ\pi^-\circ f^0\circ i^-\circ\epsilon^{-1}\). Here \(f^j\) denotes the term map
in degree \(j\), not an inverse.

\[
\psi\ne0\quad\text{in }\mathrm{Ch}^+(C).
\]

Source: derived here.
-/
theorem coefficient_ne_zero : coefficient ≠ 0 := by
  intro h
  have hh := congrArg upperReadout h
  rw [upperReadout_coefficient, upperReadout_zero] at hh
  exact coefficientModule_two_id_ne_zero hh

/-- **Upper arrow component has zero square.**

Let \(C=\mathrm{Mod}_{\mathbb Z}\), \(M=\mathbb Z/4\mathbb Z\), \(P=M[0]\), and \(a=2\,1_P\).
Write \(K=\operatorname{Cone}(a)\). The arrow endomorphism \(\theta=(2\,1_P,0)\) induces the
strict cochain map \(\psi=\operatorname{Cone}(\theta):K\to K\).

\[
(\theta\circ\theta)_{\mathrm{left}}=0.
\]

Source: derived here.
-/
theorem coefficientArrow_square_left_zero : (coefficientArrow ≫ coefficientArrow).left = 0 := by
  change ((2 : ℤ) • 𝟙 singlePlus) ≫ ((2 : ℤ) • 𝟙 singlePlus) = 0
  exact singlePlus_two_comp_two_zero

/-- **Lower arrow component has zero square.**

Let \(C=\mathrm{Mod}_{\mathbb Z}\), \(M=\mathbb Z/4\mathbb Z\), \(P=M[0]\), and \(a=2\,1_P\).
Write \(K=\operatorname{Cone}(a)\). The arrow endomorphism \(\theta=(2\,1_P,0)\) induces the
strict cochain map \(\psi=\operatorname{Cone}(\theta):K\to K\).

\[
(\theta\circ\theta)_{\mathrm{right}}=0.
\]

Source: derived here.
-/
theorem coefficientArrow_square_right_zero : (coefficientArrow ≫ coefficientArrow).right = 0 := by
  change (0 : singlePlus ⟶ singlePlus) ≫ 0 = 0
  simp

/-- **Strict cone coefficient has zero square.**

Let \(C=\mathrm{Mod}_{\mathbb Z}\), \(M=\mathbb Z/4\mathbb Z\), \(P=M[0]\), and \(a=2\,1_P\).
Write \(K=\operatorname{Cone}(a)\). The arrow endomorphism \(\theta=(2\,1_P,0)\) induces the
strict cochain map \(\psi=\operatorname{Cone}(\theta):K\to K\).

\[
\psi\circ\psi=0\quad\text{in }\mathrm{Ch}^+(C).
\]

Source: derived here.
-/
theorem coefficient_square_zero : coefficient ≫ coefficient = 0 := by
  have hl : ((CochainComplex.Plus.ι C).mapArrow.map
      (coefficientArrow ≫ coefficientArrow)).left = 0 := by
    change (coefficientArrow ≫ coefficientArrow).left.hom = 0
    rw [coefficientArrow_square_left_zero]
    rfl
  have hr : ((CochainComplex.Plus.ι C).mapArrow.map
      (coefficientArrow ≫ coefficientArrow)).right = 0 := by
    change (coefficientArrow ≫ coefficientArrow).right.hom = 0
    rw [coefficientArrow_square_right_zero]
    rfl
  have h := CochainComplex.mappingConeArrowFunctor_map_eq_zero C
    ((CochainComplex.Plus.ι C).mapArrow.map (coefficientArrow ≫ coefficientArrow)) hl hr
  unfold coefficient
  rw [← Functor.map_comp]
  apply ObjectProperty.hom_ext
  exact h

/-- **Strict cone coefficient differs from the identity.**

Let \(C=\mathrm{Mod}_{\mathbb Z}\), \(M=\mathbb Z/4\mathbb Z\), \(P=M[0]\), and \(a=2\,1_P\).
Write \(K=\operatorname{Cone}(a)\). The arrow endomorphism \(\theta=(2\,1_P,0)\) induces the
strict cochain map \(\psi=\operatorname{Cone}(\theta):K\to K\).

\[
\psi\ne1_K\quad\text{in }\mathrm{Ch}^+(C).
\]

Source: derived here.
-/
theorem coefficient_ne_id : coefficient ≠ 𝟙 originalCone := by
  intro h
  have hh := coefficient_square_zero
  rw [h, Category.id_comp] at hh
  exact coefficient_ne_zero (h.trans hh)

/-- **Strict cone coefficient is not monic.**

Let \(C=\mathrm{Mod}_{\mathbb Z}\), \(M=\mathbb Z/4\mathbb Z\), \(P=M[0]\), and \(a=2\,1_P\).
Write \(K=\operatorname{Cone}(a)\). The arrow endomorphism \(\theta=(2\,1_P,0)\) induces the
strict cochain map \(\psi=\operatorname{Cone}(\theta):K\to K\).

\[
\neg\operatorname{Mono}(\psi)\quad\text{in }\mathrm{Ch}^+(C).
\]

Source: derived here.
-/
theorem coefficient_not_mono : ¬ Mono coefficient := by
  intro h
  letI : Mono coefficient := h
  have hh : coefficient ≫ coefficient = (0 : originalCone ⟶ originalCone) ≫ coefficient := by
    simp [coefficient_square_zero]
  exact coefficient_ne_zero ((cancel_mono coefficient).mp hh)

/-- **Strict cone coefficient is not epic.**

Let \(C=\mathrm{Mod}_{\mathbb Z}\), \(M=\mathbb Z/4\mathbb Z\), \(P=M[0]\), and \(a=2\,1_P\).
Write \(K=\operatorname{Cone}(a)\). The arrow endomorphism \(\theta=(2\,1_P,0)\) induces the
strict cochain map \(\psi=\operatorname{Cone}(\theta):K\to K\).

\[
\neg\operatorname{Epi}(\psi)\quad\text{in }\mathrm{Ch}^+(C).
\]

Source: derived here.
-/
theorem coefficient_not_epi : ¬ Epi coefficient := by
  intro h
  letI : Epi coefficient := h
  have hh : coefficient ≫ coefficient = coefficient ≫ (0 : originalCone ⟶ originalCone) := by
    simp [coefficient_square_zero]
  exact coefficient_ne_zero ((cancel_epi coefficient).mp hh)

/-- **Strict cone coefficient is not invertible.**

Let \(C=\mathrm{Mod}_{\mathbb Z}\), \(M=\mathbb Z/4\mathbb Z\), \(P=M[0]\), and \(a=2\,1_P\).
Write \(K=\operatorname{Cone}(a)\). The arrow endomorphism \(\theta=(2\,1_P,0)\) induces the
strict cochain map \(\psi=\operatorname{Cone}(\theta):K\to K\).

\[
\neg\operatorname{IsIso}(\psi)\quad\text{in }\mathrm{Ch}^+(C).
\]

Source: derived here.
-/
theorem coefficient_not_isIso : ¬ IsIso coefficient := by
  intro h
  letI : IsIso coefficient := h
  exact coefficient_not_mono inferInstance

/-- **Original differential coordinate.**

Let \(M=\mathbb Z/4\mathbb Z\), \(P=M[0]\), \(K=\operatorname{Cone}(2\,1_P)\), and
\(\epsilon:P^0\simeq M\). Using the native upper inclusion and lower projection, put
\(D=\epsilon\circ\pi^-\circ d_K^{-1,0}\circ i^+\circ\epsilon^{-1}:M\to M\).

\[
D=\epsilon\circ\pi^-\circ d_K^{-1,0}\circ i^+\circ\epsilon^{-1}:M\to M.
\]

Source: derived here.
-/
def differentialReadout : coefficientModule ⟶ coefficientModule :=
  singleZeroIso.inv ≫ (CochainComplex.mappingCone.inl originalArrow.hom.hom).v
    0 (-1) (by norm_num) ≫ originalCone.obj.d (-1) 0 ≫
    (CochainComplex.mappingCone.snd originalArrow.hom.hom).v 0 0 (add_zero 0) ≫
    singleZeroIso.hom

/-- **Finite-cone differential is multiplication by two.**

Let \(M=\mathbb Z/4\mathbb Z\), \(P=M[0]\), \(K=\operatorname{Cone}(2\,1_P)\), and
\(\epsilon:P^0\simeq M\). Using the native upper inclusion and lower projection, put
\(D=\epsilon\circ\pi^-\circ d_K^{-1,0}\circ i^+\circ\epsilon^{-1}:M\to M\).

\[
D=2\,1_M.
\]

Source: derived here.
-/
theorem differentialReadout_eq_two : differentialReadout = (2 : ℤ) • 𝟙 coefficientModule := by
  have h := CochainComplex.mappingCone.inl_v_d originalArrow.hom.hom
    0 (-1) 1 (by norm_num) (by norm_num)
  have hd : singleComplex.d 0 1 = 0 :=
    HomologicalComplex.single_obj_d (.up ℤ) 0 coefficientModule 0 1
  rw [hd, zero_comp, sub_zero] at h
  change (CochainComplex.mappingCone.inl originalArrow.hom.hom).v
      0 (-1) (by norm_num) ≫ originalCone.obj.d (-1) 0 =
    ((2 : ℤ) • 𝟙 singleComplex).f 0 ≫
      (CochainComplex.mappingCone.inr originalArrow.hom.hom).f 0 at h
  simpa only [differentialReadout, Category.assoc,
    CochainComplex.mappingCone.inr_f_snd_v, Category.comp_id,
    HomologicalComplex.zsmul_f_apply, HomologicalComplex.id_f,
    Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp,
    Iso.inv_hom_id] using congrArg (fun f => singleZeroIso.inv ≫ f ≫
      (CochainComplex.mappingCone.snd originalArrow.hom.hom).v 0 0 (add_zero 0) ≫
      singleZeroIso.hom) h

/-- **Differential on the residue element one.**

Let \(M=\mathbb Z/4\mathbb Z\), \(P=M[0]\), \(K=\operatorname{Cone}(2\,1_P)\), and
\(\epsilon:P^0\simeq M\). Using the native upper inclusion and lower projection, put
\(D=\epsilon\circ\pi^-\circ d_K^{-1,0}\circ i^+\circ\epsilon^{-1}:M\to M\).

\[
D(1)=2\quad\text{in }M.
\]

Source: derived here.
-/
theorem differentialReadout_one : differentialReadout.hom (1 : ZMod 4) = 2 := by
  rw [differentialReadout_eq_two]
  change (2 : ℤ) • (1 : ZMod 4) = 2
  norm_num [zsmul_eq_mul]

/-- **Nonzero finite-cone differential.**

Let \(M=\mathbb Z/4\mathbb Z\), \(P=M[0]\), \(K=\operatorname{Cone}(2\,1_P)\), and
\(\epsilon:P^0\simeq M\). Using the native upper inclusion and lower projection, put
\(D=\epsilon\circ\pi^-\circ d_K^{-1,0}\circ i^+\circ\epsilon^{-1}:M\to M\).

\[
D\ne0.
\]

Source: derived here.
-/
theorem differentialReadout_ne_zero : differentialReadout ≠ 0 := by
  rw [differentialReadout_eq_two]
  exact coefficientModule_two_id_ne_zero

/-- **Exact faithful forgetful coefficient functor.**

Let \(C=\mathrm{Mod}_{\mathbb Z}\), with its native additive-group forgetful functor.

\[
V:\mathrm{Mod}_{\mathbb Z}\longrightarrow\mathrm{Ab},\qquad M\longmapsto\text{the underlying
additive group}.
\]

Source: derived here.
-/
abbrev exactForget : C ⥤ AddCommGrpCat.{0} := forget₂ C AddCommGrpCat.{0}

section NativeDerived

variable [HasDerivedCategory.{1} C] [HasDerivedCategory.{1} AddCommGrpCat.{0}]

/-- **Exact-forgetful derived cone comparison.**

Let \(C=\mathrm{Mod}_{\mathbb Z}\), \(V:C\to\mathrm{Ab}\) be the exact faithful forgetful functor,
and fix the native bounded-below derived categories. Put \(M=\mathbb Z/4\mathbb Z\),
\(K=\operatorname{Cone}(2\,1_{M[0]})\), and \(\psi=\operatorname{Cone}(2\,1_{M[0]},0)\). Write
\(RV=R^+V\), \(Q_C,Q_{\mathrm{Ab}}\) for localization, and \(\kappa=\eta_V(K)^{-1}:RV(Q_CK)\simeq
Q_{\mathrm{Ab}}(V_*K)\).

\[
\kappa:RV(Q_CK)\simeq Q_{\mathrm{Ab}}(V_*K).
\]

The comparison is the inverse of the native derived unit on the original cone.

Source: derived here.
-/
def exactForgetConeModelIso :
    exactForget.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj originalCone) ≅
      DerivedCategory.Plus.Q.obj (exactForget.mapCochainComplexPlus.obj originalCone) :=
  Functor.rightDerivedFunctorPlusExactConeIso exactForget originalArrow

/-- **Exact-forgetful comparison retains the coefficient map.**

Let \(C=\mathrm{Mod}_{\mathbb Z}\), \(V:C\to\mathrm{Ab}\) be the exact faithful forgetful functor,
and fix the native bounded-below derived categories. Put \(M=\mathbb Z/4\mathbb Z\),
\(K=\operatorname{Cone}(2\,1_{M[0]})\), and \(\psi=\operatorname{Cone}(2\,1_{M[0]},0)\). Write
\(RV=R^+V\), \(Q_C,Q_{\mathrm{Ab}}\) for localization, and \(\kappa=\eta_V(K)^{-1}:RV(Q_CK)\simeq
Q_{\mathrm{Ab}}(V_*K)\).

\[
\kappa\circ RV(Q_C\psi)=Q_{\mathrm{Ab}}(V_*\psi)\circ\kappa.
\]

Source: derived here.
-/
@[reassoc]
theorem exactForgetConeModel_map :
    exactForget.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map coefficient) ≫
        exactForgetConeModelIso.hom =
      exactForgetConeModelIso.hom ≫
        DerivedCategory.Plus.Q.map (exactForget.mapCochainComplexPlus.map coefficient) :=
  Functor.rightDerivedFunctorPlusExactConeIso_naturality exactForget coefficientArrow

/-- **Derived coefficient has zero square.**

Let \(C=\mathrm{Mod}_{\mathbb Z}\), \(V:C\to\mathrm{Ab}\) be the exact faithful forgetful functor,
and fix the native bounded-below derived categories. Put \(M=\mathbb Z/4\mathbb Z\),
\(K=\operatorname{Cone}(2\,1_{M[0]})\), and \(\psi=\operatorname{Cone}(2\,1_{M[0]},0)\). Write
\(RV=R^+V\), \(Q_C,Q_{\mathrm{Ab}}\) for localization, and \(\kappa=\eta_V(K)^{-1}:RV(Q_CK)\simeq
Q_{\mathrm{Ab}}(V_*K)\).

\[
RV(Q_C\psi)\circ RV(Q_C\psi)=0.
\]

This is the derived square-zero assertion; it does not assert that this derived morphism is
nonzero.

Source: derived here.
-/
theorem exactForget_derived_coefficient_square_zero :
    exactForget.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map coefficient) ≫
        exactForget.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map coefficient) = 0 :=
  Functor.rightDerivedFunctorPlusExactMap_square_zero exactForget originalCone coefficient
    coefficient_square_zero

/-- **Faithful reflection of cone homology vanishing.**

Let \(C=\mathrm{Mod}_{\mathbb Z}\), \(V:C\to\mathrm{Ab}\) be the exact faithful forgetful functor,
and fix the native bounded-below derived categories. Put \(M=\mathbb Z/4\mathbb Z\),
\(K=\operatorname{Cone}(2\,1_{M[0]})\), and \(\psi=\operatorname{Cone}(2\,1_{M[0]},0)\). Write
\(RV=R^+V\), \(Q_C,Q_{\mathrm{Ab}}\) for localization, and \(\kappa=\eta_V(K)^{-1}:RV(Q_CK)\simeq
Q_{\mathrm{Ab}}(V_*K)\).

\[
H_{\mathrm{Ab}}^n(RV(Q_CK))=0\quad\Longleftrightarrow\quad H_C^nK=0.
\]

Source: derived here.
-/
theorem exactForget_derived_homology_isZero_iff (n : ℤ) :
    IsZero ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{0} n).obj
        (exactForget.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj originalCone))) ↔
      IsZero (originalCone.obj.homology n) :=
  Functor.isZero_rightDerivedFunctorPlus_homology_iff_of_faithful exactForget originalCone n

end NativeDerived

end CochainComplex.RightDerivedExactZModFour
