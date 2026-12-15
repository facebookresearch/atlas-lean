/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.KoszulComplex.Polynomial.CoefficientChainActions
public import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-!
# Actual polynomial Koszul quotient cutoffs and coefficient squares

For `p ≤ q`, native `Submodule.factor` maps the quotient by coefficient filtration `p` to the
quotient by filtration `q`. The original differential commutes with these factors, giving a
whole-complex cutoff map whose components are epimorphisms. Coefficient change commutes with
the same factors on the actual representatives, and the original exterior projections retain
their whole-complex squares. No finite variable set or coefficient exactness is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace KoszulComplex

universe u v w

variable {R : Type u} [CommRing R] {S : Type w} [CommRing S] {I : Type v}

local notation "F" A n p => polynomialCoefficientFiltration (I := I) A n p
local notation "κ" A n h =>
  Submodule.factor (polynomialCoefficientFiltration_mono (R := A) (I := I) n h)

/-- Actual coefficient change commutes with the native quotient cutoff on representatives. -/
theorem polynomialCoefficientQuotientMap_cutoff (f : R →+* S) (n : ℕ)
    {p q : ℕ} (hpq : p ≤ q) :
    (polynomialCoefficientQuotientMap (I := I) f n q).comp (κ R n hpq) =
      (κ S n hpq).comp (polynomialCoefficientQuotientMap f n p) := by
  ext x
  refine Submodule.Quotient.induction_on _ x ?_
  intro c
  simp only [LinearMap.comp_apply, Submodule.factor_mk, polynomialCoefficientQuotientMap_mk]

section Differential

variable [LinearOrder I]

/-- The native quotient cutoff commutes with the actual descended differential. -/
theorem polynomialCoefficientQuotientDifferential_cutoff (n : ℕ)
    {p q : ℕ} (hpq : p ≤ q) :
    (κ R n hpq).comp (polynomialCoefficientQuotientDifferential (I := I) (R := R) n p) =
      (polynomialCoefficientQuotientDifferential n q).comp (κ R (n + 1) hpq) := by
  ext x
  refine Submodule.Quotient.induction_on _ x ?_
  intro c
  simp only [LinearMap.comp_apply, Submodule.factor_mk,
    polynomialCoefficientQuotientDifferential_mk]

/-- Native cutoff factors form the actual whole-complex map between the two quotients. -/
def polynomialCoefficientQuotientComplexMap {p q : ℕ} (hpq : p ≤ q) :
    polynomialCoefficientQuotientComplex (R := R) (I := I) p ⟶
      polynomialCoefficientQuotientComplex q :=
  ChainComplex.ofHom
    (fun n => ModuleCat.ofHom (κ R n hpq))
    (fun n => by
      rw [polynomialCoefficientQuotientComplex_d_succ,
        polynomialCoefficientQuotientComplex_d_succ]
      apply ModuleCat.hom_ext
      ext x
      exact (LinearMap.congr_fun (polynomialCoefficientQuotientDifferential_cutoff n hpq) x).symm)

/-- The actual whole-complex cutoff retains the native factor in every degree. -/
theorem polynomialCoefficientQuotientComplexMap_f {p q : ℕ} (hpq : p ≤ q) (n : ℕ) :
    (polynomialCoefficientQuotientComplexMap (I := I) (R := R) hpq).f n =
      ModuleCat.ofHom (κ R n hpq) := rfl

/-- Each actual cutoff component is epi by the native surjectivity of quotient factors. -/
instance polynomialCoefficientQuotientComplexMap_f_epi {p q : ℕ} (hpq : p ≤ q) (n : ℕ) :
    Epi ((polynomialCoefficientQuotientComplexMap (I := I) (R := R) hpq).f n) := by
  rw [polynomialCoefficientQuotientComplexMap_f, ModuleCat.epi_iff_surjective]
  exact Submodule.factor_surjective
    (polynomialCoefficientFiltration_mono (R := R) (I := I) n hpq)

/-- Equal cutoffs give the identity of the actual quotient complex. -/
theorem polynomialCoefficientQuotientComplexMap_id (p : ℕ) :
    polynomialCoefficientQuotientComplexMap (I := I) (R := R) (p := p) (q := p) le_rfl =
      𝟙 (polynomialCoefficientQuotientComplex p) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  ext x
  refine Submodule.Quotient.induction_on _ x ?_
  intro c
  rfl

/-- Actual whole-complex cutoffs retain source-first composition. -/
theorem polynomialCoefficientQuotientComplexMap_comp {p q r : ℕ}
    (hpq : p ≤ q) (hqr : q ≤ r) :
    polynomialCoefficientQuotientComplexMap (I := I) (R := R) hpq ≫
        polynomialCoefficientQuotientComplexMap hqr =
      polynomialCoefficientQuotientComplexMap (hpq.trans hqr) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  ext x
  change κ R n hqr (κ R n hpq x) = κ R n (hpq.trans hqr) x
  refine Submodule.Quotient.induction_on _ x ?_
  intro c
  simp only [Submodule.factor_mk]

/-- The underlying cutoff map is the image of the same actual module-complex cutoff. -/
abbrev polynomialUnderlyingCutoffMap {p q : ℕ} (hpq : p ≤ q) :
    polynomialUnderlyingQuotientComplex (I := I) R p ⟶ polynomialUnderlyingQuotientComplex R q :=
  ((forget₂ (ModuleCat.{max u v} R) (AddCommGrpCat.{max u v})).mapHomologicalComplex
    (ComplexShape.down ℕ)).map (polynomialCoefficientQuotientComplexMap hpq)

/-- The original exterior quotient projections retain the actual whole-complex cutoff. -/
theorem polynomialUnderlyingQuotientProjection_cutoff {p q : ℕ} (hpq : p ≤ q) :
    polynomialUnderlyingQuotientProjection (I := I) R p ≫ polynomialUnderlyingCutoffMap hpq =
      polynomialUnderlyingQuotientProjection R q := by
  apply HomologicalComplex.hom_ext
  intro n
  apply AddCommGrpCat.ext
  intro z
  change κ R n hpq ((F R n p).mkQ ((polynomialExteriorBasis R n).repr z)) =
    (F R n q).mkQ ((polynomialExteriorBasis R n).repr z)
  rw [Submodule.factor_mk]

/-- Actual coefficient endomorphisms commute with the same underlying whole-complex cutoff. -/
theorem polynomialUnderlyingQuotientEnd_cutoff (f : R →+* R) {p q : ℕ} (hpq : p ≤ q) :
    polynomialUnderlyingQuotientEnd (I := I) R f p ≫ polynomialUnderlyingCutoffMap hpq =
      polynomialUnderlyingCutoffMap hpq ≫ polynomialUnderlyingQuotientEnd R f q := by
  apply HomologicalComplex.hom_ext
  intro n
  apply AddCommGrpCat.ext
  intro x
  change κ R n hpq (polynomialCoefficientQuotientMap f n p x) =
    polynomialCoefficientQuotientMap f n q (κ R n hpq x)
  exact (LinearMap.congr_fun (polynomialCoefficientQuotientMap_cutoff f n hpq) x).symm

end Differential

end KoszulComplex
