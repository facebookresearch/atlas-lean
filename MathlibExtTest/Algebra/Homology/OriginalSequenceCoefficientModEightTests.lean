/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.OriginalSequenceCoefficientTransformations
public import MathlibExt.Algebra.Homology.IdentityConeHomologySequence
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Nonzero ring-eight original connecting maps and coefficient-natural scalar three

The original coefficient is ZMod eight. The existing native identity-cone
boundary is nonzero, and the actual coefficient transformation is scalar three
on every integer module. Its naturality with the original boundary and with
all sequence arrows is earned from native module linearity. The scalar-three
boundary is nonzero and differs from the original boundary; its coordinate
readout is multiplication by three, without changing the original complexes.
Composition in these formulas uses diagram order \(a\,;\,b\): first \(a\), then \(b\).
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open HomologicalComplex.HomologySequence

namespace CochainComplex.OriginalSequenceCoefficientModEight

/-- **Original module category.**

Use the native \(C=\mathrm{Mod}_{\mathbb Z}\) in universe zero.

Source: derived here.
-/
abbrev C := ModuleCat.{0} ℤ

/-- **Original ring-eight coefficient module.**

Use \(M=\mathbb Z/8\mathbb Z\) with its native integer-module structure.

Source: derived here.
-/
abbrev M : C := ModuleCat.of ℤ (ZMod 8)

/-- **Original single coefficient complex.**

The actual ordinary complex is \(X=M[0]\).

Source: derived here.
-/
def X : CochainComplex C ℤ := (HomologicalComplex.single C (.up ℤ) (0 : ℤ)).obj M

/-- **Actual original identity-cone short exact sequence.**

Use \(S:X\to\operatorname{Cone}(1_X)\to X[1]\), with native degreewise splitting.

Source: derived here.
-/
def S : ShortComplex (CochainComplex C ℤ) := originalConeSequence (𝟙 X)

/-- **Original identity-cone sequence is short exact.**

The existing native degreewise splitting earns short exactness of \(S\).

Source: derived here.
-/
def hS : S.ShortExact := originalConeSequence_shortExact (𝟙 X)

/-- **Actual sequence object.**

The original \(S\), together with its earned exactness, is an object of the
native short-exact-sequence category.

Source: derived here.
-/
def sequenceObject : OriginalShortExactSequences C (.up ℤ) := ⟨S, hS⟩

/-- **Actual original connecting boundary.**

Use \(\delta:H^{-1}(X[1])\to H^0(X)\), the native boundary of \(S\).

Source: derived here.
-/
def δ : S.X₃.homology (-1) ⟶ S.X₁.homology 0 := hS.δ (-1) 0 (by omega)

/-- **The original boundary is invertible.**

The original identity cone contracts, so the actual \(\delta\) is an isomorphism.

Source: derived here.
-/
theorem δ_isIso : IsIso δ := by
  have h : (-1 : ℤ) + 1 = 0 := by omega
  simpa only [δ, hS, h] using originalIdentityCone_delta_isIso X (-1)

attribute [local instance] δ_isIso

/-- **Native original target coordinate.**

The actual single-complex homology gives \(e:H^0(X)\simeq M\).

Source: derived here.
-/
def targetIso : S.X₁.homology 0 ≅ M :=
  HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 M

/-- **Original source coordinate earned from the actual boundary.**

The original \(\delta\) and target coordinate define \(s=\delta\,;\,e\).

Source: derived here.
-/
def sourceIso : S.X₃.homology (-1) ≅ M := asIso δ ≪≫ targetIso

/-- **Original boundary coordinate reader.**

For the actual boundary-domain arrow \(f\), use \(R(f)=s^{-1}\,;\,f\,;\,e\).

Source: derived here.
-/
def readout (f : S.X₃.homology (-1) ⟶ S.X₁.homology 0) : M ⟶ M :=
  sourceIso.inv ≫ f ≫ targetIso.hom

/-- **Actual original boundary reads as identity.**

The original maps give \(R(\delta)=1_M\).

Source: derived here.
-/
theorem readout_δ : readout δ = 𝟙 M := by
  simp [readout, sourceIso, Category.assoc]

/-- **Actual scalar coefficient boundary readout.**

For every integer \(a\), the same original reader gives \(R(a\delta)=a1_M\).

Source: derived here.
-/
theorem readout_zsmul (a : ℤ) : readout (a • δ) = a • 𝟙 M := by
  change sourceIso.inv ≫ (a • δ) ≫ targetIso.hom = a • 𝟙 M
  rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp]
  change a • readout δ = a • 𝟙 M
  rw [readout_δ]

/-- **Original scalar-three ring value.**

The actual scalar-three boundary has readout \(R(3\delta)(1)=3\).

Source: derived here.
-/
theorem three_boundary_readout_one : (readout ((3 : ℤ) • δ)).hom (1 : ZMod 8) = 3 := by
  rw [readout_zsmul]
  change (3 : ℤ) • (1 : ZMod 8) = 3
  norm_num [zsmul_eq_mul]

/-- **Original scalar-three boundary is nonzero.**

The actual map \(3\delta\) is nonzero on the same original boundary objects.

Source: derived here.
-/
theorem three_boundary_ne_zero : (3 : ℤ) • δ ≠ 0 := by
  intro h
  have hh := congrArg (fun f => (readout f).hom (1 : ZMod 8)) h
  rw [three_boundary_readout_one] at hh
  norm_num [readout] at hh

/-- **Original scalar-three boundary differs from the original boundary.**

The actual maps satisfy \(3\delta\neq\delta\), since their ring-eight values
on the original coefficient unit are three and one.

Source: derived here.
-/
theorem three_boundary_ne_boundary : (3 : ℤ) • δ ≠ δ := by
  intro h
  have hh := congrArg (fun f => (readout f).hom (1 : ZMod 8)) h
  rw [three_boundary_readout_one, readout_δ] at hh
  norm_num at hh

/-- **Actual scalar-three coefficient transformation on every original module.**

Use \(η:1_C\to1_C\) with \(η_N=3\,1_N\); native linearity earns naturality.

Source: derived here.
-/
def scalarThree : 𝟭 C ⟶ 𝟭 C where
  app N := ModuleCat.ofHom (3 • LinearMap.id : N →ₗ[ℤ] N)
  naturality f := by
    apply ModuleCat.hom_ext
    ext x
    change (3 : ℤ) • f.hom x = f.hom ((3 : ℤ) • x)
    exact (f.hom.map_smul _ _).symm

/-- **Actual scalar-three coefficient transformation is nonidentity.**

The original natural transformation \(η\) differs from the identity, witnessed
at the ring-eight module and its unit.

Source: derived here.
-/
theorem scalarThree_ne_id : scalarThree ≠ 𝟙 (𝟭 C) := by
  intro h
  have hh := congrArg (fun η : 𝟭 C ⟶ 𝟭 C => (η.app M).hom (1 : ZMod 8)) h
  change (3 : ℤ) • (1 : ZMod 8) = 1 at hh
  norm_num [zsmul_eq_mul] at hh

/-- **Actual scalar-three connecting naturality on the original sequence object.**

The new natural connecting transformations satisfy
\(\delta_1\,;\,H^0(η_1)=H^{-1}(η_3)\,;\,\delta_1\) at the actual \(S\).

Source: derived here.
-/
theorem scalarThree_connecting_square :
    (coefficientSequenceConnecting (.up ℤ) (𝟭 C) (-1) 0 (by omega)).app sequenceObject ≫
      (coefficientSequenceHomologyFirstMap (.up ℤ) (𝟭 C) (𝟭 C) scalarThree 0).app sequenceObject =
    (coefficientSequenceHomologyLastMap (.up ℤ) (𝟭 C) (𝟭 C) scalarThree (-1)).app sequenceObject ≫
      (coefficientSequenceConnecting (.up ℤ) (𝟭 C) (-1) 0 (by omega)).app sequenceObject :=
  CategoryTheory.congr_app
    (coefficientSequenceConnecting_naturality (.up ℤ) (𝟭 C) (𝟭 C) scalarThree
      (-1) 0 (by omega)) sequenceObject

end CochainComplex.OriginalSequenceCoefficientModEight
