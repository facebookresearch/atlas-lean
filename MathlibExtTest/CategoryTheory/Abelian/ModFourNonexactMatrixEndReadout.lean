/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientArrowEndPolynomialReadout
public import MathlibExtTest.CategoryTheory.Abelian.ModFourNonexactSingleHomologyCoefficientTests

/-!
# Genuine nonexact tensor coefficients retain ordered matrix endomorphism readouts

The published nonflat two-coordinate mod-two tensor functor is nonexact and has a
nonprojective image of the free mod-four source. Its native matrix coefficients
$E_{12},E_{21}$ are nonzero, noninvertible and noncommuting. The original independent
zero-differential complex has an actual invertible identity readout. The new native
coefficient-arrow laws therefore retain the two different homology orders and the
actual square-zero operator, without exactness or mapped-projectivity premises.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open CochainComplex CochainComplex.HomComplex

namespace MathlibExtTest.ModFourNonexactMatrixEndReadout

open MathlibExtTest.ModFourAllPositiveExt
open MathlibExtTest.ModFourTensorCoefficientMatrix
open MathlibExtTest.ModFourNonexactSingleHomologyCoefficient

abbrev T : C ⥤ C := tensorVectorCoefficient
private instance : T.Additive := by infer_instance

/-- **The actual nonexact tensor endomorphisms define two native coefficient arrows.**
Fix $R=\mathbb Z/4$, $C=\operatorname{ModuleCat}^{0}_R$ and
$V=(\mathbb Z/2)^2$ with the actual quotient action. Let $T=V\otimes_R-$,
$A=E_{12}$ and $\tau_A=(\operatorname{tensoringLeft}C)(A)$.
The native $a\in\operatorname{End}(\operatorname{Arrow.mk}\mathrm{id}_T)$ has
both components $\tau_A$. The identity coefficient gives its structural square.

Source: derived here. -/
def matrixArrowA : End (Arrow.mk (𝟙 T)) :=
  End.of (Arrow.homMk coefficientA coefficientA (by rw [Category.comp_id, Category.id_comp]))

/-- **The other actual matrix defines its own native coefficient-arrow endomorphism.**
For $R=\mathbb Z/4$, $V=(\mathbb Z/2)^2$ with reduction action, $T=V\otimes_R-$
and $B=E_{21}$, let $\tau_B=(\operatorname{tensoringLeft}C)(B)$.
The native $b\in\operatorname{End}(\operatorname{Arrow.mk}\mathrm{id}_T)$ has
both components $\tau_B$. No invertibility or commutativity is assumed.

Source: derived here. -/
def matrixArrowB : End (Arrow.mk (𝟙 T)) :=
  End.of (Arrow.homMk coefficientB coefficientB (by rw [Category.comp_id, Category.id_comp]))

private lemma unit_A : coefficientA.app P ≫ vectorUnitIso.hom =
    vectorUnitIso.hom ≫ matrixA := by
  change (matrixA ▷ (𝟙_ C)) ≫ (ρ_ V).hom = (ρ_ V).hom ≫ matrixA
  exact MonoidalCategory.rightUnitor_naturality matrixA

private lemma unit_B : coefficientB.app P ≫ vectorUnitIso.hom =
    vectorUnitIso.hom ≫ matrixB := by
  change (matrixB ▷ (𝟙_ C)) ≫ (ρ_ V).hom = (ρ_ V).hom ≫ matrixB
  exact MonoidalCategory.rightUnitor_naturality matrixB

private lemma unit_AB : (coefficientA.app P ≫ coefficientB.app P) ≫ vectorUnitIso.hom =
    vectorUnitIso.hom ≫ matrixA ≫ matrixB := by
  rw [Category.assoc, unit_B, ← Category.assoc, unit_A, Category.assoc]

private lemma unit_BA : (coefficientB.app P ≫ coefficientA.app P) ≫ vectorUnitIso.hom =
    vectorUnitIso.hom ≫ matrixB ≫ matrixA := by
  rw [Category.assoc, unit_A, ← Category.assoc, unit_B, Category.assoc]

private lemma source_matrix_orders_ne :
    coefficientA.app P ≫ coefficientB.app P ≠ coefficientB.app P ≫ coefficientA.app P := by
  intro h
  have hm : matrixA ≫ matrixB = matrixB ≫ matrixA := by
    apply (cancel_epi vectorUnitIso.hom).1
    rw [← unit_AB, ← unit_BA, h]
  have hv := congrArg (fun f : V ⟶ V => f ((1 : M₀), (0 : M₀))) hm
  change (0 : M₀ × M₀) = ((1 : M₀), (0 : M₀)) at hv
  exact (by decide : (0 : M₀) ≠ 1) (congrArg Prod.fst hv)

/-- **The original identity class has its actual tensor coefficient readout in every degree.**
Fix $R=\mathbb Z/4$, free $P=R$, $V=(\mathbb Z/2)^2$ with reduction action,
nonexact $T=V\otimes_R-$, original $Z^n=P,d_Z=0$ and $n\in\mathbb Z$.
The native $u_n=r_{\mathrm{id}_T,P,Z,n}([\mathrm{id}_P])$ is a morphism
$TP\to H^n(TZ)$ using the actual original normalized mapped class.
Its invertibility is the published zero-differential identity readout property.

Source: derived here. -/
def matrixIdentityReadout (n : ℤ) :
    T.obj P ⟶ ((T.mapHomologicalComplex (.up ℤ)).obj zeroComplex).homology n :=
  coefficientHomologyReadout T T (𝟙 T) P zeroComplex n (identityClass n)

private lemma matrixIdentityReadout_eq (n : ℤ) :
    matrixIdentityReadout n = mappedIdentityHomology n := by
  have h : (((𝟙 T).mapHomologicalComplex (.up ℤ)).app zeroComplex) =
      𝟙 ((T.mapHomologicalComplex (.up ℤ)).obj zeroComplex) := by
    apply HomologicalComplex.hom_ext
    intro i
    rfl
  change _ ≫ HomologicalComplex.homologyMap
    (((𝟙 T).mapHomologicalComplex (.up ℤ)).app zeroComplex) n = _
  rw [h, HomologicalComplex.homologyMap_id, Category.comp_id] <;> rfl

private instance identity_readout_isIso (n : ℤ) : IsIso (matrixIdentityReadout n) := by
  rw [matrixIdentityReadout_eq]
  exact mappedIdentityHomology_isIso n

/-- **The native matrix coefficient acts through the actual source matrix readout.**
For $R=\mathbb Z/4$, free $P=R$, nonexact $T=(\mathbb Z/2)^2\otimes_R-$,
unbounded $Z^n=P,d=0$, $n\in\mathbb Z$ and actual $a$ from $E_{12}$,
the native equation is $u_n;H^n((a_R)_Z)=\tau_{A,P};u_n$.
This preserves the original component and needs no exactness or projectivity
of the nonprojective object $TP$.

Source: derived here. -/
lemma matrixArrowA_readout (n : ℤ) :
    matrixIdentityReadout n ≫ HomologicalComplex.homologyMap
        ((matrixArrowA.asHom.right.mapHomologicalComplex (.up ℤ)).app zeroComplex) n =
      coefficientA.app P ≫ matrixIdentityReadout n :=
  coefficientHomologyReadout_arrowEnd T T (𝟙 T) P zeroComplex n matrixArrowA (identityClass n)

/-- **The two actual noninvertible matrix homology orders remain different.**
Fix $R=\mathbb Z/4$, free $P=R$, nonexact $T=(\mathbb Z/2)^2\otimes_R-$,
unbounded $Z^n=P,d=0$, $n\in\mathbb Z$ and native arrows $a,b$ from $E_{12},E_{21}$.
Then $u_n;H^n((a_R)_Z);H^n((b_R)_Z)$ differs from the reversed order.
The native unitor reads the two original source matrix orders at $(1,0)$;
cancellation of the actual identity readout retains that noncommutation.

Source: derived here. -/
lemma matrix_readout_orders_noncommute (n : ℤ) :
    matrixIdentityReadout n ≫ HomologicalComplex.homologyMap
        ((matrixArrowA.asHom.right.mapHomologicalComplex (.up ℤ)).app zeroComplex) n ≫
        HomologicalComplex.homologyMap
          ((matrixArrowB.asHom.right.mapHomologicalComplex (.up ℤ)).app zeroComplex) n ≠
      matrixIdentityReadout n ≫ HomologicalComplex.homologyMap
        ((matrixArrowB.asHom.right.mapHomologicalComplex (.up ℤ)).app zeroComplex) n ≫
        HomologicalComplex.homologyMap
          ((matrixArrowA.asHom.right.mapHomologicalComplex (.up ℤ)).app zeroComplex) n := by
  intro h
  change coefficientHomologyReadout T T (𝟙 T) P zeroComplex n (identityClass n) ≫
      HomologicalComplex.homologyMap
        ((matrixArrowA.asHom.right.mapHomologicalComplex (.up ℤ)).app zeroComplex) n ≫
      HomologicalComplex.homologyMap
        ((matrixArrowB.asHom.right.mapHomologicalComplex (.up ℤ)).app zeroComplex) n =
    coefficientHomologyReadout T T (𝟙 T) P zeroComplex n (identityClass n) ≫
      HomologicalComplex.homologyMap
        ((matrixArrowB.asHom.right.mapHomologicalComplex (.up ℤ)).app zeroComplex) n ≫
      HomologicalComplex.homologyMap
        ((matrixArrowA.asHom.right.mapHomologicalComplex (.up ℤ)).app zeroComplex) n at h
  rw [coefficientHomologyReadout_arrowEnd_ordered_pair,
    coefficientHomologyReadout_arrowEnd_ordered_pair] at h
  apply source_matrix_orders_ne
  exact (cancel_mono (matrixIdentityReadout n)).1 h

private lemma source_A_square_zero : coefficientA.app P ≫ coefficientA.app P = 0 := by
  have hA : matrixA ≫ matrixA = (0 : V ⟶ V) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  apply (cancel_mono vectorUnitIso.hom).1
  rw [Category.assoc, unit_A, ← Category.assoc, unit_A, Category.assoc, hA,
    comp_zero, zero_comp]

/-- **The actual nonzero matrix homology operator is square-zero in every degree.**
For $R=\mathbb Z/4$, free $P=R$, nonexact $T=(\mathbb Z/2)^2\otimes_R-$,
unbounded $Z^n=P,d=0$, $n\in\mathbb Z$ and actual $a$ from $E_{12}$,
the native $H^n((a_R)_Z)$ has square zero and is nonzero.
The coefficient-arrow ordered square and actual invertible identity readout
retain source nilpotence; the published matrix component control gives nonvanishing.

Source: derived here. -/
lemma matrixArrowA_homology_square_zero_nonzero (n : ℤ) :
    HomologicalComplex.homologyMap
        ((matrixArrowA.asHom.right.mapHomologicalComplex (.up ℤ)).app zeroComplex) n ≫
      HomologicalComplex.homologyMap
        ((matrixArrowA.asHom.right.mapHomologicalComplex (.up ℤ)).app zeroComplex) n = 0 ∧
      HomologicalComplex.homologyMap
        ((matrixArrowA.asHom.right.mapHomologicalComplex (.up ℤ)).app zeroComplex) n ≠ 0 := by
  constructor
  · apply (cancel_epi (matrixIdentityReadout n)).1
    rw [comp_zero]
    change coefficientHomologyReadout T T (𝟙 T) P zeroComplex n (identityClass n) ≫
        HomologicalComplex.homologyMap
          ((matrixArrowA.asHom.right.mapHomologicalComplex (.up ℤ)).app zeroComplex) n ≫
        HomologicalComplex.homologyMap
          ((matrixArrowA.asHom.right.mapHomologicalComplex (.up ℤ)).app zeroComplex) n = 0
    rw [coefficientHomologyReadout_arrowEnd_ordered_pair, source_A_square_zero, zero_comp]
  · exact coefficientA_homology_ne_zero n

end MathlibExtTest.ModFourNonexactMatrixEndReadout
