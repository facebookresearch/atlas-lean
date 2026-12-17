/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusIdentityCone
public import
  MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusConservativeFamilies
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# A finite identity cone and actual quasi-isomorphism reflection

The original cone of the identity on the degree-zero ZMod-four module has two
nonzero terms and a nonzero identity differential. Its actual zero map to the
zero complex is a quasi-isomorphism and becomes an isomorphism under the native
exact right-derived functor, although that strict cochain map is not an isomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex.RightDerivedConservativeIdentityCone

/-- **Integer-module category for the finite client.**

Use \(C=\mathrm{Mod}_{\mathbb Z}\) in universe \(0\).

Source: derived here.
-/
abbrev C := ModuleCat.{0} ℤ

/-- **Original residue module.**

Let \(M=\mathbb Z/4\mathbb Z\), with its standard integer-module structure.

Source: derived here.
-/
abbrev coefficientModule : C := ModuleCat.of ℤ (ZMod 4)

/-- **Original degree-zero single complex.**

The native single complex \(P=M[0]\) has \(P^0=M\) and zero terms in other degrees.

Source: derived here.
-/
def singleComplex : CochainComplex C ℤ :=
  (HomologicalComplex.single C (.up ℤ) (0 : ℤ)).obj coefficientModule

/-- **Original bounded-below single complex.**

The native object \(P\in\mathrm{Ch}^+(C)\) retains the lower bound \(0\).

Source: derived here.
-/
def singlePlus : CochainComplex.Plus C :=
  ⟨singleComplex, ⟨0, by
    rw [CochainComplex.isStrictlyGE_iff]
    intro n hn
    exact HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 coefficientModule n
      (by omega)⟩⟩

/-- **Original finite identity cone.**

Let \(K=I(P)=\operatorname{Cone}(1_P)\), using the native bounded cone.

Source: derived here.
-/
def originalCone : CochainComplex.Plus C :=
  CochainComplex.Plus.identityCone singlePlus

/-- **Actual strict map from the original cone to zero.**

The original map \(z:K\to0\) is the zero cochain map.

Source: derived here.
-/
def zeroMap : originalCone ⟶ (0 : CochainComplex.Plus C) := 0

/-- **Original degree-zero residue coordinate.**

The native single-complex coordinate is \(\epsilon:P^0\simeq M\).

Source: derived here.
-/
def singleZeroIso : singleComplex.X 0 ≅ coefficientModule :=
  HomologicalComplex.singleObjXSelf (.up ℤ) 0 coefficientModule

/-- **Nonzero original residue-module identity.**

The original coefficient module satisfies \(1_M\ne0\).

Source: derived here.
-/
theorem coefficientModule_id_ne_zero : (𝟙 coefficientModule) ≠ 0 := by
  intro h
  have hh := congrArg (fun f : coefficientModule ⟶ coefficientModule =>
    f.hom (1 : ZMod 4)) h
  change (1 : ZMod 4) = 0 at hh
  norm_num at hh

/-- **Original identity cone is acyclic.**

For every \(n\in\mathbb Z\), the actual ordinary homology satisfies \(H^nK=0\).

Source: derived here.
-/
theorem originalCone_homology_isZero (n : ℤ) :
    IsZero (originalCone.obj.homology n) :=
  CochainComplex.Plus.identityCone_homology_isZero singlePlus n

/-- **Actual original zero map is a quasi-isomorphism.**

The strict original \(z:K\to0\) belongs to the native quasi-isomorphisms.

Source: derived here.
-/
theorem zeroMap_quasiIso : QuasiIso zeroMap.hom := by
  change QuasiIso (0 : (CochainComplex.Plus.identityCone singlePlus).obj ⟶
    (0 : CochainComplex.Plus C).obj)
  exact CochainComplex.Plus.identityCone_zero_quasiIso singlePlus

/-- **Original cone term in degree minus one is nonzero.**

The native upper inclusion and projection retain the identity of \(M\), so
\(K^{-1}\) is a nonzero object.

Source: derived here.
-/
theorem originalCone_term_minus_one_not_isZero : ¬ IsZero (originalCone.obj.X (-1)) := by
  intro h
  change IsZero (HomologicalComplex.homotopyCofiber.X (𝟙 singleComplex) (-1)) at h
  have hz := h.eq_of_src
    (HomologicalComplex.homotopyCofiber.fstX (𝟙 singleComplex) (-1) 0 (by omega)) 0
  have hh := congrArg (fun f =>
    HomologicalComplex.homotopyCofiber.inlX (𝟙 singleComplex) 0 (-1) (by omega) ≫ f) hz
  have h0 : (𝟙 (singleComplex.X 0)) = 0 := by
    simpa only [HomologicalComplex.homotopyCofiber.inlX_fstX, comp_zero] using hh
  have hc := congrArg (fun f => singleZeroIso.inv ≫ f ≫ singleZeroIso.hom) h0
  exact coefficientModule_id_ne_zero (by simpa using hc)

/-- **Actual strict zero map is not monic.**

For the original \(z:K\to0\), nonzero \(K^{-1}\) gives \(\neg\mathrm{Mono}(z)\).

Source: derived here.
-/
theorem zeroMap_not_mono : ¬ Mono zeroMap := by
  intro hz
  letI := hz
  have h := (cancel_mono zeroMap).1
    (show (𝟙 originalCone) ≫ zeroMap = (0 : originalCone ⟶ originalCone) ≫ zeroMap by simp)
  have hc := congrArg (fun f : originalCone ⟶ originalCone => f.hom.f (-1)) h
  apply originalCone_term_minus_one_not_isZero
  rw [IsZero.iff_id_eq_zero]
  simpa using hc

/-- **Actual strict zero map is not an isomorphism.**

The original \(z:K\to0\) satisfies \(\neg\mathrm{IsIso}(z)\).

Source: derived here.
-/
theorem zeroMap_not_isIso : ¬ IsIso zeroMap := by
  intro h
  letI := h
  exact zeroMap_not_mono inferInstance

/-- **Original identity differential readout.**

With native upper inclusion, lower projection, and \(\epsilon:P^0\simeq M\), define
\(D=\epsilon\circ\pi^-\circ d_K^{-1,0}\circ i^+\circ\epsilon^{-1}:M\to M\).

Source: derived here.
-/
def differentialReadout : coefficientModule ⟶ coefficientModule :=
  singleZeroIso.inv ≫
    HomologicalComplex.homotopyCofiber.inlX (𝟙 singleComplex) 0 (-1) (by omega) ≫
    originalCone.obj.d (-1) 0 ≫
    HomologicalComplex.homotopyCofiber.sndX (𝟙 singleComplex) 0 ≫ singleZeroIso.hom

/-- **Original identity differential.**

The actual finite cone differential retains \(D=1_M\).

Source: derived here.
-/
theorem differentialReadout_eq_id : differentialReadout = 𝟙 coefficientModule := by
  unfold differentialReadout
  change singleZeroIso.inv ≫
      HomologicalComplex.homotopyCofiber.inlX (𝟙 singleComplex) 0 (-1) (by omega) ≫
      HomologicalComplex.homotopyCofiber.d (𝟙 singleComplex) (-1) 0 ≫
      HomologicalComplex.homotopyCofiber.sndX (𝟙 singleComplex) 0 ≫
      singleZeroIso.hom = 𝟙 coefficientModule
  rw [HomologicalComplex.homotopyCofiber.d_sndX_assoc (𝟙 singleComplex) (-1) 0
    (by omega)]
  simp [Category.assoc, Preadditive.comp_add,
    HomologicalComplex.homotopyCofiber.inlX_fstX_assoc,
    HomologicalComplex.homotopyCofiber.inlX_sndX_assoc]

/-- **Original differential on the residue element one.**

The coefficient-module term readout satisfies \(D(1)=1\) in \(\mathbb Z/4\mathbb Z\).

Source: derived here.
-/
theorem differentialReadout_one : differentialReadout.hom (1 : ZMod 4) = 1 := by
  rw [differentialReadout_eq_id]
  rfl

/-- **Original differential on the residue element two.**

The term readout satisfies \(D(2)=2\) in the original coefficient module.

Source: derived here.
-/
theorem differentialReadout_two : differentialReadout.hom (2 : ZMod 4) = 2 := by
  rw [differentialReadout_eq_id]
  rfl

/-- **Original differential on the residue element three.**

The term readout satisfies \(D(3)=3\) in the original coefficient module.

Source: derived here.
-/
theorem differentialReadout_three : differentialReadout.hom (3 : ZMod 4) = 3 := by
  rw [differentialReadout_eq_id]
  rfl

/-- **Original differential is nonzero.**

The actual finite identity cone has \(D\ne0\).

Source: derived here.
-/
theorem differentialReadout_ne_zero : differentialReadout ≠ 0 := by
  rw [differentialReadout_eq_id]
  exact coefficientModule_id_ne_zero

/-- **Exact faithful coefficient functor for the client.**

Let \(V:\mathrm{Mod}_{\mathbb Z}\to\mathrm{Ab}\) be the native forgetful functor.

Source: derived here.
-/
abbrev exactForget : C ⥤ AddCommGrpCat.{0} := forget₂ C AddCommGrpCat.{0}

/-- **Actual derived image of the original zero map is invertible.**

For the original \(z:K\to0\), the exact unit gives \(R^+V(Q_Cz)\in\mathrm{Iso}\).

Source: derived here.
-/
theorem derived_zeroMap_isIso :
    IsIso (exactForget.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map zeroMap)) := by
  exact CategoryTheory.Functor.rightDerivedFunctorPlusExact_identityCone_zero_isIso
    exactForget singlePlus

/-- **Actual quasi-isomorphism is reflected by the derived image.**

The original \(z:K\to0\) satisfies
\(R^+V(Q_Cz)\in\mathrm{Iso}\iff z\in\mathrm{QI}\).

Source: derived here.
-/
theorem derived_zeroMap_reflection :
    IsIso (exactForget.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map zeroMap)) ↔
      QuasiIso zeroMap.hom :=
  CategoryTheory.Functor.rightDerivedFunctorPlusExactMap_isIso_iff_quasiIso
    exactForget zeroMap

/-- **Actual localized original zero map is invertible.**

The strict original \(z:K\to0\) has \(Q_C(z)\in\mathrm{Iso}\).

Source: derived here.
-/
theorem localized_zeroMap_isIso : IsIso (DerivedCategory.Plus.Q.map zeroMap) := by
  rw [DerivedCategory.Plus.isIso_Q_map_iff_quasiIso]
  exact zeroMap_quasiIso

/-- **Actual original cone has zero derived image.**

The original finite complex satisfies \(R^+V(Q_CK)=0\) as a derived object.

Source: derived here.
-/
theorem derived_originalCone_isZero :
    IsZero (exactForget.rightDerivedFunctorPlus.obj
      (DerivedCategory.Plus.Q.obj originalCone)) :=
  CategoryTheory.Functor.rightDerivedFunctorPlusExact_identityCone_isZero
    exactForget singlePlus

end CochainComplex.RightDerivedConservativeIdentityCone
