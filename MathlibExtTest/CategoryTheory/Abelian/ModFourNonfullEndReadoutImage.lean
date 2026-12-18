/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientArrowEndReadout
public import MathlibExtTest.CategoryTheory.Abelian.ModFourExactFaithfulNonfullClassTests

/-!
# A genuine coefficient endomorphism takes an original readout outside its image

The native nonfull diagonal coefficient is exact and faithful. Its noninvertible
first-coordinate endomorphism acts on the nonzero original identity readout, but
the resulting morphism is not the readout of any original class. Native comparison
with mapped original homology gives the actual unequal pair coordinates. This
earns the failure of an original source-component lift and prevents an unqualified
action on the original quotient from being inferred from coefficient naturality.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CochainComplex CochainComplex.HomComplex

namespace MathlibExtTest.ModFourNonfullEndReadoutImage

open MathlibExtTest.ModFourAllPositiveExt
open MathlibExtTest.ModFourNonexactSingleHomologyCoefficient

abbrev Δ : C ⥤ C × C := Functor.diag C
abbrev θ : Δ ⟶ Δ :=
  MathlibExtTest.ModFourExactFaithfulNonfullClass.firstCoordinateCoefficient
private instance : Δ.Additive := by infer_instance
private instance : Δ.Faithful := by infer_instance
private instance : PreservesFiniteLimits Δ := by infer_instance
private instance : PreservesFiniteColimits Δ := by infer_instance
private instance : Δ.PreservesHomology := exactCoefficientPreservesHomology Δ
private instance : Projective P := by infer_instance

/-- **The actual pair-coordinate endomorphism belongs to the native coefficient arrow.**
Fix $R=\mathbb Z/4$, $C=\operatorname{ModuleCat}^{0}_R$, free $P=R$, native
$\Delta:C\to C\times C$ and $\theta_X=(\mathrm{id}_X,0)$.
For the identity coefficient $\tau=\mathrm{id}_\Delta$, the native arrow
endomorphism $a$ has $a_L=a_R=\theta$. Its structural square is the actual
identity-composition equation, without an original component lift.

Source: derived here. -/
def firstCoordinateArrow : End (Arrow.mk (𝟙 Δ)) :=
  End.of (Arrow.homMk θ θ (by rw [Category.comp_id, Category.id_comp]))

/-- **The actual coefficient endomorphism has no original source-component lift.**
For $R=\mathbb Z/4$, free $P=R$, native nonfull $\Delta$ and
$a_L(P)=(\mathrm{id}_P,0)$, no original $e:P\to P$ satisfies
$a_L(P)=\Delta(e)$. Its two coordinates would force $e=\mathrm{id}_P=0$,
contradicting the original value one at $1\in R$.

Source: derived here. -/
lemma firstCoordinateArrow_no_original_source :
    ¬ ∃ e : P ⟶ P, firstCoordinateArrow.asHom.left.app P = Δ.map e := by
  rintro ⟨e, he⟩
  have h₁ := congrArg (fun f : Δ.obj P ⟶ Δ.obj P => f.1) he
  have h₂ := congrArg (fun f : Δ.obj P ⟶ Δ.obj P => f.2) he
  change 𝟙 P = e at h₁
  change (0 : P ⟶ P) = e at h₂
  have h := h₁.trans h₂.symm
  have hv := congrArg (fun f : P ⟶ P => f (1 : R)) h
  change (1 : R) = 0 at hv
  exact (by decide : (1 : R) ≠ 0) hv

/-- **The noninvertible coefficient acts on the actual original identity readout.**
Fix $R=\mathbb Z/4$, free $P=R$, unbounded $Z^n=P,d_Z=0$, $n\in\mathbb Z$,
native diagonal $\Delta$, original $x_n=[\mathrm{id}_P]$ and actual arrow $a$.
Define $v_n=r_{\mathrm{id}_\Delta}(x_n);H^n((a_R)_Z)$.
This is a morphism $\Delta P\to H^n(\Delta Z)$ formed by the native homology
map of the first-coordinate coefficient, without asserting it has an original preimage.

Source: derived here. -/
def projectedIdentityReadout (n : ℤ) :
    Δ.obj P ⟶ ((Δ.mapHomologicalComplex (.up ℤ)).obj zeroComplex).homology n :=
  coefficientHomologyReadout Δ Δ (𝟙 Δ) P zeroComplex n (identityClass n) ≫
    HomologicalComplex.homologyMap
      ((firstCoordinateArrow.asHom.right.mapHomologicalComplex (.up ℤ)).app zeroComplex) n

/-- **The native homology comparison reads the actual unequal source coordinates.**
For $R=\mathbb Z/4$, free $P=R$, unbounded $Z^n=P,d=0$, $n\in\mathbb Z$,
native diagonal $\Delta$, first-coordinate arrow $a$ and original identity class
$x_n$, write $c:H^n(\Delta Z)\cong\Delta(H^nZ)$ for the native comparison.
Then $v_n;c=(\mathrm{id}_P,0);\Delta(\sigma_{P,Z,n}(x_n))$.
The coefficient-arrow law and existing native projection determine the equation.

Source: derived here. -/
lemma projectedIdentityReadout_comparison (n : ℤ) :
    projectedIdentityReadout n ≫ ((zeroComplex.sc n).mapHomologyIso Δ).hom =
      θ.app P ≫ Δ.map (singleSourceHomologyComparison P zeroComplex n (identityClass n)) := by
  rw [projectedIdentityReadout, coefficientHomologyReadout_arrowEnd,
    Category.assoc, coefficientHomologyReadout_comparison, Category.id_comp] <;> rfl

/-- **The projected readout is outside the actual image of every original class.**
Fix $R=\mathbb Z/4$, free projective $P=R$, unbounded $Z^n=P,d=0$,
$n\in\mathbb Z$, native exact faithful but nonfull $\Delta$, and actual
first-coordinate readout $v_n$. There is no original
$y\in H^n\operatorname{Hom}(P[0],Z)$ with $r_{\mathrm{id}_\Delta}(y)=v_n$.
Native comparison would force $(\sigma(y),\sigma(y))=(\sigma(x_n),0)$, so
$\sigma(x_n)=0$, contradicting original projective-source class reflection.

Source: derived here. -/
lemma projectedIdentityReadout_outside_original_image (n : ℤ) :
    ¬ ∃ y : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) zeroComplex n,
      coefficientHomologyReadout Δ Δ (𝟙 Δ) P zeroComplex n y = projectedIdentityReadout n := by
  rintro ⟨y, hy⟩
  have he := congrArg (fun f : Δ.obj P ⟶
      ((Δ.mapHomologicalComplex (.up ℤ)).obj zeroComplex).homology n =>
        f ≫ ((zeroComplex.sc n).mapHomologyIso Δ).hom) hy
  rw [coefficientHomologyReadout_comparison, Category.id_comp,
    projectedIdentityReadout_comparison] at he
  have h₁ := congrArg (fun f : Δ.obj P ⟶ Δ.obj (zeroComplex.homology n) => f.1) he
  have h₂ := congrArg (fun f : Δ.obj P ⟶ Δ.obj (zeroComplex.homology n) => f.2) he
  change singleSourceHomologyComparison P zeroComplex n y =
    𝟙 P ≫ singleSourceHomologyComparison P zeroComplex n (identityClass n) at h₁
  change singleSourceHomologyComparison P zeroComplex n y =
    (0 : P ⟶ P) ≫ singleSourceHomologyComparison P zeroComplex n (identityClass n) at h₂
  rw [Category.id_comp] at h₁
  rw [zero_comp] at h₂
  have hx : singleSourceHomologyComparison P zeroComplex n (identityClass n) = 0 :=
    h₁.symm.trans h₂
  have hr : coefficientHomologyReadout Δ Δ (𝟙 Δ) P zeroComplex n (identityClass n) = 0 :=
    (coefficientHomologyReadout_eq_zero_iff Δ Δ (𝟙 Δ) P zeroComplex n (identityClass n)).2
      (by change 𝟙 (Δ.obj P) ≫ Δ.map
          (singleSourceHomologyComparison P zeroComplex n (identityClass n)) = 0
          rw [Category.id_comp, hx, Δ.map_zero])
  exact identityClass_ne_zero n
    ((coefficientHomologyReadout_reflects_zero Δ Δ (𝟙 Δ) P zeroComplex n
      (identityClass n)).1 hr)

/-- **The actual noninvertible projected identity readout is nonzero.**
For $R=\mathbb Z/4$, $P=R$, unbounded $Z^n=P,d=0$, native diagonal $\Delta$,
$n\in\mathbb Z$ and its first-coordinate arrow $a$, the actual $v_n$ is nonzero.
Otherwise the original zero class would give an original preimage of $v_n$, which
the unequal native coordinates rule out. No fullness or mapped projectivity is used.

Source: derived here. -/
lemma projectedIdentityReadout_ne_zero (n : ℤ) : projectedIdentityReadout n ≠ 0 := by
  intro h
  exact projectedIdentityReadout_outside_original_image n ⟨0, by rw [map_zero, h]⟩

end MathlibExtTest.ModFourNonfullEndReadoutImage
