/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientArrowEndScalarAndModel
public import MathlibExtTest.CategoryTheory.Abelian.ModFourScalarRestrictionReadoutTests

/-!
# Actual odd and noninvertible scalar endomorphisms on restricted homology readouts

Integer restriction of the free mod-four source is nonprojective. Its actual
coefficient-arrow scalar nevertheless acts with the original integer value on
the readout. Three fixes the nonzero doubled class and moves the identity class,
so the odd scalar is distinguished from one in ordinary homology. Two kills the
nonzero doubled readout but remains nonzero on the identity readout, earning a
nonzero nonmonic homology endomorphism in every integer degree.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open CochainComplex CochainComplex.HomComplex

namespace MathlibExtTest.ModFourRestrictedScalarEndEigenvalues

open MathlibExtTest.ModFourAllPositiveExt
open MathlibExtTest.ModFourNonexactSingleHomologyCoefficient
open MathlibExtTest.ModFourScalarRestrictionReadout

abbrev D := ModuleCat.{0} ℤ
abbrev ρ : C ⥤ D := ModuleCat.restrictScalars (Int.castRingHom R)
private instance : ρ.Additive := by infer_instance
private instance : ρ.Faithful := by infer_instance
private instance : PreservesFiniteLimits ρ := by infer_instance
private instance : PreservesFiniteColimits ρ := by infer_instance
private instance : Projective P := by infer_instance

/-- **The actual native coefficient arrow carries every integer scalar.**
Fix $R=\mathbb Z/4$, $C=\operatorname{ModuleCat}^{0}_R$, integer restriction
$\rho:C\to\operatorname{ModuleCat}^{0}_{\mathbb Z}$ and $k\in\mathbb Z$.
The native $a_k\in\operatorname{End}(\operatorname{Arrow.mk}\mathrm{id}_\rho)$
has both components $k\,\mathrm{id}_\rho$. Its structural square is native
composition with the identity coefficient, with no mapped-projectivity assumption.

Source: derived here. -/
def scalarArrow (k : ℤ) : End (Arrow.mk (𝟙 ρ)) :=
  End.of (Arrow.homMk (k • 𝟙 ρ) (k • 𝟙 ρ)
    (by rw [Category.comp_id, Category.id_comp]))

/-- **The scalar coefficient source component is the actual mapped original endomorphism.**
For $R=\mathbb Z/4$, free $P=R$, integer restriction $\rho$ and $k\in\mathbb Z$,
the native scalar arrow satisfies $(a_k)_L(P)=\rho(k\,\mathrm{id}_P)$.
Additivity of the actual restriction functor retains the integer scalar; no
fullness is used to produce the original source endomorphism.

Source: derived here. -/
lemma scalarArrow_original_component (k : ℤ) :
    (scalarArrow k).asHom.left.app P = ρ.map (k • 𝟙 P) := by
  change k • 𝟙 (ρ.obj P) = ρ.map (k • 𝟙 P)
  simp only [Functor.map_zsmul, Functor.map_id]

/-- **The native target homology endomorphism retains the actual integer coefficient.**
Fix $R=\mathbb Z/4$, free $P=R$, original unbounded $Z^n=P,d_Z=0$, integer
restriction $\rho$ and $k,n\in\mathbb Z$. Define
$T_{k,n}=H^n(((a_k)_R)_Z)$ as the actual homology map of the scalar coefficient.
This is an endomorphism of $H^n(\rho Z)$; no comparison factory or invertibility
property is supplied.

Source: derived here. -/
def scalarHomologyMap (k n : ℤ) :
    ((ρ.mapHomologicalComplex (.up ℤ)).obj zeroComplex).homology n ⟶
      ((ρ.mapHomologicalComplex (.up ℤ)).obj zeroComplex).homology n :=
  HomologicalComplex.homologyMap
    (((scalarArrow k).asHom.right.mapHomologicalComplex (.up ℤ)).app zeroComplex) n

abbrev readout (n : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) zeroComplex n) :=
  coefficientHomologyReadout ρ ρ (𝟙 ρ) P zeroComplex n x

/-- **The actual homology scalar acts with its original integer on every original readout.**
For $R=\mathbb Z/4$, free $P=R$, unbounded $Z^n=P,d=0$, integer restriction
$\rho$, $k,n\in\mathbb Z$ and original class $x$, one has
$r_{\mathrm{id}_\rho}(x);T_{k,n}=k\,r_{\mathrm{id}_\rho}(x)$.
The original scalar source precomposition and the actual component equation
prove this while the integer module $\rho P$ is nonprojective.

Source: derived here. -/
lemma scalarHomologyMap_readout (k n : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) zeroComplex n) :
    readout n x ≫ scalarHomologyMap k n = k • readout n x := by
  rw [scalarHomologyMap,
    coefficientHomologyReadout_arrowEnd_original_source ρ ρ (𝟙 ρ) P zeroComplex n
      (scalarArrow k) (k • 𝟙 P) (scalarArrow_original_component k),
    singleSourceClass_precomp_integer_identity, map_zsmul]

private lemma four_identity_class_zero (n : ℤ) : (4 : ℤ) • identityClass n = 0 := by
  have h4 : (4 : ℤ) • 𝟙 P = (0 : P ⟶ P) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (4 : ℤ) • x = (0 : R)
    exact (by decide : ∀ x : R, (4 : ℤ) • x = 0) x
  simp only [identityClass, ← CohomologyClass.mk_smul,
    ← Cocycle.fromSingleMk_smul, h4, Cocycle.fromSingleMk_zero, CohomologyClass.mk_zero]

private lemma three_doubled_class (n : ℤ) :
    (3 : ℤ) • doubledIdentityClass n = doubledIdentityClass n := by
  simp only [doubledIdentityClass_eq_smul]
  rw [smul_smul,
    show (3 : ℤ) * 2 = 2 + 4 by norm_num, add_zsmul, four_identity_class_zero, add_zero]

private lemma three_identity_class_ne (n : ℤ) :
    (3 : ℤ) • identityClass n ≠ identityClass n := by
  intro h
  have hx : (2 : ℤ) • identityClass n = 0 := by
    calc
      _ = (3 : ℤ) • identityClass n - identityClass n := by
        rw [show (2 : ℤ) = 3 - 1 by norm_num, sub_zsmul, one_zsmul]
      _ = 0 := by rw [h, sub_self]
  exact doubledIdentityClass_ne_zero n (by rw [doubledIdentityClass_eq_smul, hx])

private lemma readout_doubled_ne_zero (n : ℤ) : readout n (doubledIdentityClass n) ≠ 0 := by
  intro h
  exact doubledIdentityClass_ne_zero n
    ((coefficientHomologyReadout_reflects_zero ρ ρ (𝟙 ρ) P zeroComplex n
      (doubledIdentityClass n)).1 h)

/-- **The odd homology scalar fixes the genuine nonzero doubled readout.**
Fix $R=\mathbb Z/4$, free $P=R$, unbounded $Z^n=P,d=0$, integer restriction
$\rho$ and $n\in\mathbb Z$. For the actual nonzero original doubled class
$u_n=[2\,\mathrm{id}_P]$, one has $r(u_n);T_{3,n}=r(u_n)$ and $r(u_n)\ne0$.
The equality is the original mod-four relation $3\cdot2=2$, retained in ordinary
homology without a projectivity hypothesis on $\rho P$.

Source: derived here. -/
lemma odd_scalar_fixes_nonzero_doubled_readout (n : ℤ) :
    readout n (doubledIdentityClass n) ≫ scalarHomologyMap 3 n =
        readout n (doubledIdentityClass n) ∧ readout n (doubledIdentityClass n) ≠ 0 := by
  constructor
  · rw [scalarHomologyMap_readout, ← map_zsmul, three_doubled_class]
  · exact readout_doubled_ne_zero n

/-- **The same odd homology scalar differs from one on the identity readout.**
For $R=\mathbb Z/4$, free $P=R$, unbounded $Z^n=P,d=0$, integer restriction
$\rho$ and $n\in\mathbb Z$, the actual identity input $x_n=[\mathrm{id}_P]$
satisfies $r(x_n);T_{3,n}\ne r(x_n)$. Exact faithful readout injectivity reflects
the original distinction $3x_n\ne x_n$, so the ordinary homology control
distinguishes three from one.

Source: derived here. -/
lemma odd_scalar_moves_identity_readout (n : ℤ) :
    readout n (identityClass n) ≫ scalarHomologyMap 3 n ≠ readout n (identityClass n) := by
  intro h
  rw [scalarHomologyMap_readout, ← map_zsmul] at h
  exact three_identity_class_ne n
    (coefficientHomologyReadout_injective ρ ρ (𝟙 ρ) P zeroComplex n h)

private lemma two_doubled_readout_zero (n : ℤ) :
    readout n (doubledIdentityClass n) ≫ scalarHomologyMap 2 n = 0 := by
  rw [scalarHomologyMap_readout, ← map_zsmul, doubledIdentityClass_eq_smul,
    smul_smul, show (2 : ℤ) * 2 = 4 by norm_num, four_identity_class_zero, map_zero]

/-- **The actual scalar-two homology endomorphism is nonmonic in every integer degree.**
Fix $R=\mathbb Z/4$, free $P=R$, unbounded $Z^n=P,d=0$, integer restriction
$\rho$ and $n\in\mathbb Z$. The native $T_{2,n}$ is not monic: its composite
with the genuine nonzero $r(u_n)$ is zero. The original class is projective-source,
while the restricted integer source is actually nonprojective.

Source: derived here. -/
lemma scalar_two_homology_not_mono (n : ℤ) : ¬ Mono (scalarHomologyMap 2 n) := by
  intro h
  letI := h
  apply readout_doubled_ne_zero n
  apply (cancel_mono (scalarHomologyMap 2 n)).1
  rw [two_doubled_readout_zero, zero_comp]

/-- **The scalar-two homology endomorphism remains nonzero on the identity readout.**
For $R=\mathbb Z/4$, free $P=R$, unbounded $Z^n=P,d=0$, integer restriction
$\rho$ and $n\in\mathbb Z$, the actual native $T_{2,n}\ne0$.
Its composite with $r(x_n)$ is $r(u_n)\ne0$, retaining the original nonzero
two while exhibiting a genuine noninvertible homology operator.

Source: derived here. -/
lemma scalar_two_homology_ne_zero (n : ℤ) : scalarHomologyMap 2 n ≠ 0 := by
  intro h
  apply readout_doubled_ne_zero n
  have hs := scalarHomologyMap_readout 2 n (identityClass n)
  rw [h, comp_zero, ← map_zsmul, ← doubledIdentityClass_eq_smul] at hs
  exact hs.symm

end MathlibExtTest.ModFourRestrictedScalarEndEigenvalues
