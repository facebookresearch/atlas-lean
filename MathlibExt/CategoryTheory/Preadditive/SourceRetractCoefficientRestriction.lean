/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Preadditive.RetractSourceHomCancellation
public import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# Coefficient restriction for actual source retracts

For an actual retract \(X\triangleleft Y\) in preadditive \(C\), let
\(B=\operatorname{Cent}(i\circ r)\). An arbitrary ring map \(\rho:A\to B\)
reindexes the published opposite-centralizer hom-group modules.
The original source restriction and extension remain linear over \(A^{\mathrm{op}}\).

Native restriction of scalars supplies the actual coefficient compatibility.
The underlying additive maps and original arrows do not
change. No commutativity, central-image or invertibility condition is imposed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.WeightedKernel

universe u v uA uB uM uN

/-- **Native scalar restriction supplies linear-map scalar compatibility.**
For \(\chi:A\to B\) and two \(B\)-modules, restrict both scalar structures
along \(\chi\). Every original \(B\)-linear map then commutes with the
actual \(A\)-scalar action, without a commutative-ring premise.

Source: derived here.
-/
theorem compatibleSMul_compHom
    {A : Type uA} [Ring A] {B : Type uB} [Ring B]
    {M : Type uM} [AddCommGroup M] [Module B M]
    {N : Type uN} [AddCommGroup N] [Module B N] (χ : A →+* B) :
    letI := Module.compHom M χ
    letI := Module.compHom N χ
    LinearMap.CompatibleSMul M N A B := by
  letI := Module.compHom M χ
  letI := Module.compHom N χ
  exact ⟨fun f a x => f.map_smul (χ a) x⟩

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {X Y : C} (r : Retract X Y) (Z : C)
  {A : Type uA} [Ring A]
  (ρ : A →+* Subring.centralizer ({retractEndProjector r} : Set (End Y)))

/-- **The larger source hom group restricts the actual opposite coefficients.**
For \(\rho:A\to\operatorname{Cent}(i\circ r)\), use native restriction of
the published larger hom-group module along \(\rho^{\mathrm{op}}\).

Source: derived here.
-/
def largerSourceCoefficients : Module Aᵐᵒᵖ (Y ⟶ Z) := by
  letI := retractLargerSourceHomModule r Z
  exact Module.compHom _ (RingHom.op ρ)

/-- **The smaller source hom group uses the actual compressed restricted coefficients.**
For the same \(\rho\), restrict the published smaller hom-group module.
Its scalar action is precomposition by \(c(\rho(a))\).

Source: derived here.
-/
def smallerSourceCoefficients : Module Aᵐᵒᵖ (X ⟶ Z) := by
  letI := retractSmallerSourceHomModule r Z
  exact Module.compHom _ (RingHom.op ρ)

/-- **The larger coefficient formula retains original source precomposition.**
For \(a\in A\) and \(f:Y\to Z\), \(a^{\mathrm{op}}f=f\circ\rho(a)\).
The original centralizer inclusion supplies the underlying endomorphism.

Source: derived here.
-/
theorem largerSourceCoefficients_smul (a : A) (f : Y ⟶ Z) :
    letI := largerSourceCoefficients r Z ρ
    MulOpposite.op a • f = (ρ a).val.asHom ≫ f := rfl

/-- **The smaller coefficient formula retains original compressed precomposition.**
For \(a\in A\) and \(f:X\to Z\), \(a^{\mathrm{op}}f=f\circ c(\rho(a))\).
No additional coefficient-compatibility map is supplied.

Source: derived here.
-/
theorem smallerSourceCoefficients_smul (a : A) (f : X ⟶ Z) :
    letI := smallerSourceCoefficients r Z ρ
    MulOpposite.op a • f = (retractCentralizerAction r (ρ a)).asHom ≫ f := rfl

/-- **The original source restriction is linear after arbitrary coefficient reindexing.**
For \(\rho:A\to\operatorname{Cent}(i\circ r)\), native restriction of scalars
makes the published \(f\mapsto f\circ i\) map \(A^{\mathrm{op}}\)-linear.

Source: derived here.
-/
def restrictSourceCoefficients :
    letI := largerSourceCoefficients r Z ρ
    letI := smallerSourceCoefficients r Z ρ
    (Y ⟶ Z) →ₗ[Aᵐᵒᵖ] (X ⟶ Z) := by
  letI := retractLargerSourceHomModule r Z
  letI := retractSmallerSourceHomModule r Z
  letI := largerSourceCoefficients r Z ρ
  letI := smallerSourceCoefficients r Z ρ
  letI := compatibleSMul_compHom (M := Y ⟶ Z) (N := X ⟶ Z) (RingHom.op ρ)
  exact (retractSourceRestrict r Z).restrictScalars Aᵐᵒᵖ

/-- **The original source extension is linear after coefficient reindexing.**
The same native scalar restriction makes \(g\mapsto g\circ r\) linear
over \(A^{\mathrm{op}}\), using the original published extension.

Source: derived here.
-/
def extendSourceCoefficients :
    letI := smallerSourceCoefficients r Z ρ
    letI := largerSourceCoefficients r Z ρ
    (X ⟶ Z) →ₗ[Aᵐᵒᵖ] (Y ⟶ Z) := by
  letI := retractLargerSourceHomModule r Z
  letI := retractSmallerSourceHomModule r Z
  letI := largerSourceCoefficients r Z ρ
  letI := smallerSourceCoefficients r Z ρ
  letI := compatibleSMul_compHom (M := X ⟶ Z) (N := Y ⟶ Z) (RingHom.op ρ)
  exact (retractSourceExtend r Z).restrictScalars Aᵐᵒᵖ

/-- **Coefficient restriction keeps the literal original inclusion reader.**
For \(f:Y\to Z\), the restricted coefficient-linear map still equals \(f\circ i\).

Source: derived here.
-/
theorem restrictSourceCoefficients_apply (f : Y ⟶ Z) :
    letI := largerSourceCoefficients r Z ρ
    letI := smallerSourceCoefficients r Z ρ
    restrictSourceCoefficients r Z ρ f = r.i ≫ f := rfl

/-- **Coefficient extension keeps the literal original retraction reader.**
For \(f:X\to Z\), the extended coefficient-linear map still equals \(f\circ r\).

Source: derived here.
-/
theorem extendSourceCoefficients_apply (f : X ⟶ Z) :
    letI := largerSourceCoefficients r Z ρ
    letI := smallerSourceCoefficients r Z ρ
    extendSourceCoefficients r Z ρ f = r.r ≫ f := rfl

/-- **The original source retract identity survives arbitrary coefficient reindexing.**
For the two reindexed modules, restriction after extension is the original
smaller morphism, using only \(r\circ i=1_X\).

Source: derived here.
-/
theorem restrictSourceCoefficients_extend (f : X ⟶ Z) :
    letI := largerSourceCoefficients r Z ρ
    letI := smallerSourceCoefficients r Z ρ
    restrictSourceCoefficients r Z ρ (extendSourceCoefficients r Z ρ f) = f := by
  letI := largerSourceCoefficients r Z ρ
  letI := smallerSourceCoefficients r Z ρ
  change r.i ≫ (r.r ≫ f) = f
  rw [← Category.assoc, r.retract, Category.id_comp]

/-- **The original coefficient-reindexed source restriction is surjective.**
Every smaller hom-group element is the restriction of its original extension.
No faithful scalar map or flatness condition is needed.

Source: derived here.
-/
theorem restrictSourceCoefficients_surjective :
    letI := largerSourceCoefficients r Z ρ
    letI := smallerSourceCoefficients r Z ρ
    Function.Surjective (restrictSourceCoefficients r Z ρ) := by
  letI := largerSourceCoefficients r Z ρ
  letI := smallerSourceCoefficients r Z ρ
  intro f
  exact ⟨extendSourceCoefficients r Z ρ f, restrictSourceCoefficients_extend r Z ρ f⟩

/-- **The native source quotient has the original smaller coefficient hom group.**
For arbitrary \(\rho\), the quotient by the actual reindexed restriction
kernel identifies linearly with \(\operatorname{Hom}(X,Z)\).

Source: derived here.
-/
def sourceCoefficientsQuotientEquiv :
    letI := largerSourceCoefficients r Z ρ
    letI := smallerSourceCoefficients r Z ρ
    ((Y ⟶ Z) ⧸ (restrictSourceCoefficients r Z ρ).ker) ≃ₗ[Aᵐᵒᵖ] (X ⟶ Z) := by
  letI := largerSourceCoefficients r Z ρ
  letI := smallerSourceCoefficients r Z ρ
  exact (restrictSourceCoefficients r Z ρ).quotKerEquivOfSurjective
    (restrictSourceCoefficients_surjective r Z ρ)

end CategoryTheory.Limits.WeightedKernel
