/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.LinearAlgebra.OriginalIntegerAssociatedStepTests
public import MathlibExt.Algebra.Homology.IdentityConeHomologySequence
public import MathlibExt.LinearAlgebra.OriginalFilteredConnectingSquares
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Tactic

/-!
# A nonzero original connecting map on the actual integer filtration quotient

The coefficient module is the original integer upper-step quotient by the span
of six. Its single complex has the native identity-cone short exact sequence.
The actual connecting boundary is invertible. Using that earned boundary and the
native single-complex comparison gives its original coefficient readout.
Scalar two has a nonzero value and kills an explicit nonzero class; scalar three
has a nonidentity value. These are values of the actual original boundary after
its earned coordinate readout, not an assumed model or infinity comparison.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open OriginalIntegerAssociatedStep

namespace CochainComplex.OriginalIntegerQuotientConnecting

/-- **Original integer-module category.**

Use the native \(C=\mathrm{Mod}_{\mathbb Z}\) in universe zero.

Source: derived here.
-/
abbrev C := ModuleCat.{0} ℤ

/-- **Actual original filtration quotient as coefficient module.**

Let \(M=G=\mathbb Z/\operatorname{span}_{\mathbb Z}\{6\}\), the original
associated-step quotient constructed from the actual integer filtration.

Source: derived here.
-/
abbrev M : C := ModuleCat.of ℤ G

/-- **Original single quotient complex.**

Use the actual ordinary \(X=M[0]\).

Source: derived here.
-/
def X : CochainComplex C ℤ := (HomologicalComplex.single C (.up ℤ) (0 : ℤ)).obj M

/-- **Actual original identity-cone short sequence.**

The original native sequence is \(S:X\to\operatorname{Cone}(1_X)\to X[1]\).

Source: derived here.
-/
def S : ShortComplex (CochainComplex C ℤ) := originalConeSequence (𝟙 X)

/-- **The actual original sequence is short exact.**

Native degreewise splitting proves short exactness of the same original \(S\).

Source: derived here.
-/
def hS : S.ShortExact := originalConeSequence_shortExact (𝟙 X)

/-- **Actual native original connecting boundary.**

Use \(δ:H^{-1}(X[1])\to H^0(X)\), the original boundary of \(S\).

Source: derived here.
-/
def δ : S.X₃.homology (-1) ⟶ S.X₁.homology 0 := hS.δ (-1) 0 (by omega)

/-- **The actual original boundary is invertible.**

The native identity-cone homotopy contracts the middle complex and makes \(δ\) iso.

Source: derived here.
-/
theorem δ_isIso : IsIso δ := by
  have h : (-1 : ℤ) + 1 = 0 := by omega
  simpa only [δ, hS, h] using originalIdentityCone_delta_isIso X (-1)

attribute [local instance] δ_isIso

/-- **Original coefficient target homology coordinate.**

The native single-complex comparison gives \(e:H^0(X)\simeq M\).

Source: derived here.
-/
def targetIso : S.X₁.homology 0 ≅ M :=
  HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 M

/-- **Original source coordinate earned from the actual boundary.**

Use \(s=δ\,;\,e\), with the actual native \(δ\) and original target comparison.

Source: derived here.
-/
def sourceIso : S.X₃.homology (-1) ≅ M := asIso δ ≪≫ targetIso

/-- **Actual original connecting-map coefficient reader.**

For the original-domain map \(f\), set \(R(f)=s^{-1}\,;\,f\,;\,e\).

Source: derived here.
-/
def readout (f : S.X₃.homology (-1) ⟶ S.X₁.homology 0) : M ⟶ M :=
  sourceIso.inv ≫ f ≫ targetIso.hom

/-- **The actual original boundary reads as identity.**

The earned coordinate maps give \(R(δ)=1_M\).

Source: derived here.
-/
theorem readout_δ : readout δ = 𝟙 M := by
  simp [readout, sourceIso, Category.assoc]

/-- **The actual scalar-boundary reader keeps its original coefficient action.**

For every integer \(a\), \(R(aδ)=a\,1_M\).

Source: derived here.
-/
theorem readout_zsmul (a : ℤ) : readout (a • δ) = a • 𝟙 M := by
  change sourceIso.inv ≫ (a • δ) ≫ targetIso.hom = a • 𝟙 M
  rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp]
  change a • readout δ = a • 𝟙 M
  rw [readout_δ]

/-- **Actual original connecting boundary has a nonzero quotient value.**

The original class \([3]\neq0\) is preserved by \(R(δ)=1_M\).

Source: derived here.
-/
theorem boundary_readout_class_three : (readout δ).hom (cls 3) = cls 3 := by
  rw [readout_δ]
  rfl

/-- **The actual original connecting map is nonzero.**

The actual \(δ\) cannot vanish because its original class-three readout is nonzero.

Source: derived here.
-/
theorem δ_ne_zero : δ ≠ 0 := by
  intro h
  have hh := congrArg (fun f => (readout f).hom (cls 3)) h
  rw [boundary_readout_class_three] at hh
  exact cls_three_ne_zero (by simpa [readout] using hh)

/-- **Actual scalar-two boundary readout kills the original class three.**

The original scalar-boundary readout satisfies \(R(2δ)([3])=[6]=0\).

Source: derived here.
-/
theorem two_boundary_readout_class_three : (readout ((2 : ℤ) • δ)).hom (cls 3) = 0 := by
  rw [readout_zsmul]
  change (2 : ℤ) • cls 3 = 0
  have h : (2 : ℤ) • cls 3 = two (cls 3) := rfl
  rw [h, two_cls_three_zero]

/-- **Actual scalar-two boundary has a nonzero original quotient value.**

The original value \(R(2δ)([1])\neq0\) has residue two modulo six.

Source: derived here.
-/
theorem two_boundary_readout_class_one_ne_zero :
    (readout ((2 : ℤ) • δ)).hom (cls 1) ≠ 0 := by
  rw [readout_zsmul]
  change (2 : ℤ) • cls 1 ≠ 0
  have h : (2 : ℤ) • cls 1 = two (cls 1) := rfl
  rw [h]
  exact two_cls_one_ne_zero

/-- **Actual scalar-three boundary readout differs from identity.**

The actual coefficient readout \(R(3δ)\neq1_M\) follows from the original
scalar-three associated-step map's nonidentity on class one.

Source: derived here.
-/
theorem three_boundary_readout_ne_id : readout ((3 : ℤ) • δ) ≠ 𝟙 M := by
  rw [readout_zsmul]
  intro h
  have hh : three = LinearMap.id := by
    apply LinearMap.ext
    intro x
    have hx := congrArg (fun f : M ⟶ M => f.hom x) h
    exact hx
  exact three_ne_id hh

end CochainComplex.OriginalIntegerQuotientConnecting
