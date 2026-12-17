/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.IdentityConeHomologySequence
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# A nonzero original ordinary connecting morphism over ZMod four

The native cone sequence of the identity on the single ZMod-four module has an
acyclic middle complex. Its original boundary is invertible and nonzero. Its
actual inverse supplies the original shifted-homology coordinate, so the boundary
readout is the identity on the coefficient module. Scalars two and three are
read on the same original nonzero connecting map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex.ExactFunctorNonzeroConnectingModFour

/-- **Original integer-module category.**

Use \(C=\mathrm{Mod}_{\mathbb Z}\) in universe \(0\).

Source: derived here.
-/
abbrev C := ModuleCat.{0} ℤ

/-- **Original coefficient module.**

Let \(M=\mathbb Z/4\mathbb Z\) with its native integer-module action.

Source: derived here.
-/
abbrev M : C := ModuleCat.of ℤ (ZMod 4)

/-- **Original single complex.**

Let \(X=M[0]\), the native ordinary single complex in integer degree zero.

Source: derived here.
-/
def X : CochainComplex C ℤ :=
  (HomologicalComplex.single C (.up ℤ) (0 : ℤ)).obj M

/-- **Original identity-cone sequence.**

Use the native short complex \(S:X\to\operatorname{Cone}(1_X)\to X[1]\).

Source: derived here.
-/
abbrev S : ShortComplex (CochainComplex C ℤ) := originalConeSequence (𝟙 X)

/-- **Original sequence is short exact.**

The native degreewise splitting proves \(0\to X\to\operatorname{Cone}(1_X)\to X[1]\to0\).

Source: derived here.
-/
def hS : S.ShortExact := originalConeSequence_shortExact (𝟙 X)

/-- **Actual original connecting morphism.**

Let \(\delta:H^{-1}(X[1])\to H^0(X)\) be the actual native boundary of \(S\).

Source: derived here.
-/
def δ : S.X₃.homology (-1) ⟶ S.X₁.homology 0 :=
  hS.δ (-1) 0 (by omega)

/-- **Actual original boundary is invertible.**

The native contracting homotopy of the middle identity cone gives \(\delta\in\mathrm{Iso}\).

Source: derived here.
-/
theorem δ_isIso : IsIso δ := by
  have h : (-1 : ℤ) + 1 = 0 := by omega
  simpa only [δ, hS, h] using originalIdentityCone_delta_isIso X (-1)

attribute [local instance] δ_isIso

/-- **Original target homology coordinate.**

The native single-complex comparison gives \(e:H^0(X)\simeq M\).

Source: derived here.
-/
def targetIso : S.X₁.homology 0 ≅ M :=
  HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 M

/-- **Original source homology coordinate earned from the actual boundary.**

The actual boundary and target coordinate give \(s=e\circ\delta:H^{-1}(X[1])\simeq M\).

Source: derived here.
-/
def sourceIso : S.X₃.homology (-1) ≅ M := asIso δ ≪≫ targetIso

/-- **Actual connecting readout in the original coordinates.**

For \(f:H^{-1}(X[1])\to H^0(X)\), define \(R(f)=e\circ f\circ s^{-1}:M\to M\).

Source: derived here.
-/
def readout (f : S.X₃.homology (-1) ⟶ S.X₁.homology 0) : M ⟶ M :=
  sourceIso.inv ≫ f ≫ targetIso.hom

/-- **Original connecting readout is the identity.**

The actual native boundary satisfies \(R(\delta)=1_M\).

Source: derived here.
-/
theorem readout_δ : readout δ = 𝟙 M := by
  simp [readout, sourceIso, Category.assoc]

/-- **Original identity of the coefficient module is nonzero.**

The native integer-module identity satisfies \(1_M\ne0\).

Source: derived here.
-/
theorem id_ne_zero : (𝟙 M) ≠ 0 := by
  intro h
  have hh := congrArg (fun f : M ⟶ M => f.hom (1 : ZMod 4)) h
  change (1 : ZMod 4) = 0 at hh
  norm_num at hh

/-- **Actual original connecting morphism is nonzero.**

The actual native boundary satisfies \(\delta\ne0\), because its original readout is \(1_M\).

Source: derived here.
-/
theorem δ_ne_zero : δ ≠ 0 := by
  intro h
  have hh := congrArg readout h
  rw [readout_δ] at hh
  exact id_ne_zero (by simpa [readout] using hh)

/-- **Original scalar connecting readout.**

For every integer \(a\), \(R(a\delta)=a\,1_M\).

Source: derived here.
-/
theorem readout_zsmul (a : ℤ) : readout (a • δ) = a • 𝟙 M := by
  change sourceIso.inv ≫ (a • δ) ≫ targetIso.hom = a • 𝟙 M
  rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp]
  change a • readout δ = a • 𝟙 M
  rw [readout_δ]

/-- **Original scalar-two readout on residue one.**

The actual connecting coefficient satisfies \(R(2\delta)(1)=2\).

Source: derived here.
-/
theorem two_readout_one : (readout ((2 : ℤ) • δ)).hom (1 : ZMod 4) = 2 := by
  rw [readout_zsmul]
  change (2 : ℤ) • (1 : ZMod 4) = 2
  norm_num [zsmul_eq_mul]

/-- **Original scalar-two readout kills residue two.**

The actual connecting coefficient satisfies \(R(2\delta)(2)=0\).

Source: derived here.
-/
theorem two_readout_two : (readout ((2 : ℤ) • δ)).hom (2 : ZMod 4) = 0 := by
  rw [readout_zsmul]
  change (2 : ℤ) • (2 : ZMod 4) = 0
  norm_num [zsmul_eq_mul]

/-- **Original scalar-three readout on residue one.**

The actual connecting coefficient satisfies \(R(3\delta)(1)=3\).

Source: derived here.
-/
theorem three_readout_one : (readout ((3 : ℤ) • δ)).hom (1 : ZMod 4) = 3 := by
  rw [readout_zsmul]
  change (3 : ℤ) • (1 : ZMod 4) = 3
  norm_num [zsmul_eq_mul]

/-- **Exact faithful coefficient functor for the original sequence.**

Let \(V:\mathrm{Mod}_{\mathbb Z}\to\mathrm{Ab}\) be the native exact forgetful functor.

Source: derived here.
-/
abbrev V : C ⥤ AddCommGrpCat.{0} := forget₂ C AddCommGrpCat.{0}

/-- **Actual coefficient image of the original boundary is nonzero.**

The faithful exact functor retains the actual original map: \(V(\delta)\ne0\).

Source: derived here.
-/
theorem mapped_δ_ne_zero : V.map δ ≠ 0 := by
  intro h
  have hh : V.map δ = V.map (0 : S.X₃.homology (-1) ⟶ S.X₁.homology 0) := by
    simpa using h
  exact δ_ne_zero (V.map_injective hh)

/-- **Actual mapped connecting boundary is conjugate to the original.**

The native mapped boundary satisfies
\(\epsilon_0(X)\circ\delta_{V_cS}=V(\delta)\circ\epsilon_{-1}(X[1])\).

Source: derived here.
-/
theorem mapped_boundary_square :
    (HomologySequence.exactFunctorShortExact V hS).δ (-1) 0 (by omega) ≫
        (CategoryTheory.Functor.complexHomologyFunctorIso V (.up ℤ) 0).hom.app S.X₁ =
      (CategoryTheory.Functor.complexHomologyFunctorIso V (.up ℤ) (-1)).hom.app S.X₃ ≫
        V.map δ :=
  HomologySequence.exactFunctor_δ V hS (-1) 0 (by omega)

/-- **Actual native mapped connecting morphism is nonzero.**

The native boundary of the actual mapped sequence satisfies \(\delta_{V_cS}\ne0\).
The original chart is an isomorphism and retains the nonzero map \(V(\delta)\).

Source: derived here.
-/
theorem mapped_boundary_ne_zero :
    (HomologySequence.exactFunctorShortExact V hS).δ (-1) 0 (by omega) ≠ 0 := by
  intro h
  have hs := mapped_boundary_square
  rw [h, zero_comp] at hs
  have hz :
      (CategoryTheory.Functor.complexHomologyFunctorIso V (.up ℤ) (-1)).hom.app S.X₃ ≫
          V.map δ = 0 := hs.symm
  have hv : V.map δ = 0 :=
    (cancel_epi
      (CategoryTheory.Functor.complexHomologyFunctorIso V (.up ℤ) (-1)).hom.app S.X₃).1
        (by simpa using hz)
  exact mapped_δ_ne_zero hv

end CochainComplex.ExactFunctorNonzeroConnectingModFour
