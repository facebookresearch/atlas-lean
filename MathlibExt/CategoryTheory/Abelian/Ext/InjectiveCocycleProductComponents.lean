/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.InjectiveCocycleProduct

/-!
# Components of the computed cocycle product

The native singleton equivalence computes the actual component of a product cocycle.
For a first cocycle of degree `a` and the KI-earned lifted second cocycle of degree `b`,
the degree-`a+b` component is the first singleton component followed by the lifted
cochain component at `a,a+b`. This formula prescribes no value of that lifted component.

The component is an actual cocycle map, and its native singleton cocycle represents
the independently descended quotient product. These formulas keep all integer degrees.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v

namespace CochainComplex.HomComplex.Cochain

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
variable {X : C} {L M : CochainComplex C ℤ}

/-- Compose a native singleton cochain with an arbitrary homogeneous cochain. Its
actual component is the given singleton map followed by the second cochain component. -/
theorem fromSingleMk_comp {p q r a b c : ℤ} (f : X ⟶ L.X q)
    (y : Cochain L M b) (hpa : p + a = q) (hqb : q + b = r) (hab : a + b = c) :
    (fromSingleMk f hpa).comp y hab =
      fromSingleMk (f ≫ y.v q r hqb) (show p + c = r by omega) := by
  apply (fromSingleEquiv (X := X) (K := M)
    (p := p) (q := r) (n := c) (show p + c = r by omega)).injective
  rw [fromSingleEquiv_fromSingleMk, fromSingleEquiv_apply,
    Cochain.comp_v _ _ hab p q r hpa hqb, fromSingleMk_v]
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- The singleton component of a homogeneous product is the first singleton component
followed by the second cochain component. All cochains are native Hom-complex cochains. -/
theorem fromSingleEquiv_comp {p q r a b c : ℤ}
    (x : Cochain ((CochainComplex.singleFunctor C p).obj X) L a)
    (y : Cochain L M b) (hpa : p + a = q) (hqb : q + b = r) (hab : a + b = c) :
    fromSingleEquiv (show p + c = r by omega) (x.comp y hab) =
      fromSingleEquiv hpa x ≫ y.v q r hqb := by
  rw [← fromSingleMk_fromSingleEquiv hpa x, fromSingleMk_comp,
    fromSingleEquiv_fromSingleMk]

end CochainComplex.HomComplex.Cochain

namespace CategoryTheory.InjectiveResolution

open CochainComplex HomComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X Y Z : C}

/-- The actual singleton component of the cocycle representing the computed product.
It is obtained from the independently constructed native cocycle product, not from
the desired Ext value. -/
def cohomologyClassProductComponent (IY : InjectiveResolution Y)
    (IZ : InjectiveResolution Z) {a b c : ℤ}
    (x : Cocycle ((CochainComplex.singleFunctor C 0).obj X) IY.cochainComplex a)
    (τ : CohomologyClass ((CochainComplex.singleFunctor C 0).obj Y) IZ.cochainComplex b)
    (h : a + b = c) : X ⟶ IZ.cochainComplex.X c :=
  Cochain.fromSingleEquiv (zero_add c)
    ((x.comp (CohomologyClass.liftCocycleOfQuasiIso IY.ι' τ) h) : Cochain _ _ c)

/-- The computed component is the first singleton map followed by the actual lifted
cochain component. No periodicity or identity of the latter is assumed. -/
theorem cohomologyClassProductComponent_formula (IY : InjectiveResolution Y)
    (IZ : InjectiveResolution Z) {a b c : ℤ}
    (x : Cocycle ((CochainComplex.singleFunctor C 0).obj X) IY.cochainComplex a)
    (τ : CohomologyClass ((CochainComplex.singleFunctor C 0).obj Y) IZ.cochainComplex b)
    (h : a + b = c) :
    cohomologyClassProductComponent IY IZ x τ h =
      Cochain.fromSingleEquiv (zero_add a) (x : Cochain _ _ a) ≫
        (CohomologyClass.liftCocycleOfQuasiIso IY.ι' τ).val.v a c h :=
  Cochain.fromSingleEquiv_comp (x : Cochain _ _ a)
    (CohomologyClass.liftCocycleOfQuasiIso IY.ι' τ).val (zero_add a) h h

/-- The computed singleton component satisfies the actual outgoing cocycle equation
in the supplied target resolution. -/
theorem cohomologyClassProductComponent_cocycle (IY : InjectiveResolution Y)
    (IZ : InjectiveResolution Z) {a b c : ℤ}
    (x : Cocycle ((CochainComplex.singleFunctor C 0).obj X) IY.cochainComplex a)
    (τ : CohomologyClass ((CochainComplex.singleFunctor C 0).obj Y) IZ.cochainComplex b)
    (h : a + b = c) :
    cohomologyClassProductComponent IY IZ x τ h ≫ IZ.cochainComplex.d c (c + 1) = 0 := by
  let z := x.comp (CohomologyClass.liftCocycleOfQuasiIso IY.ι' τ) h
  have hz := z.δ_eq_zero (c + 1)
  rw [← Cochain.fromSingleMk_fromSingleEquiv (zero_add c) (z : Cochain _ _ c),
    Cochain.δ_fromSingleMk _ _ (c + 1) (c + 1) (zero_add (c + 1))] at hz
  have hmap := congrArg
    (Cochain.fromSingleEquiv (X := X) (K := IZ.cochainComplex)
      (p := 0) (q := c + 1) (n := c + 1) (zero_add (c + 1))) hz
  simpa only [Cochain.fromSingleEquiv_fromSingleMk, map_zero] using hmap

/-- The native singleton cocycle of the computed component represents the quotient
product. Its cocycle proof is earned from the actual product cocycle above. -/
theorem cohomologyClassProduct_component_representative (IY : InjectiveResolution Y)
    (IZ : InjectiveResolution Z) {a b c : ℤ}
    (x : Cocycle ((CochainComplex.singleFunctor C 0).obj X) IY.cochainComplex a)
    (τ : CohomologyClass ((CochainComplex.singleFunctor C 0).obj Y) IZ.cochainComplex b)
    (h : a + b = c) :
    cohomologyClassProduct IY IZ (CohomologyClass.mk x) τ h =
      CohomologyClass.mk
        (Cocycle.fromSingleMk (cohomologyClassProductComponent IY IZ x τ h)
          (zero_add c) (c + 1) rfl
          (cohomologyClassProductComponent_cocycle IY IZ x τ h)) := by
  rw [cohomologyClassProduct_mk]
  congr 1
  apply Cocycle.ext
  exact (Cochain.fromSingleMk_fromSingleEquiv (zero_add c)
    ((x.comp (CohomologyClass.liftCocycleOfQuasiIso IY.ι' τ) h) : Cochain _ _ c)).symm

end CategoryTheory.InjectiveResolution
