/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.KoszulComplex.Polynomial.ExteriorCoefficientMaps
public import MathlibExt.Algebra.Homology.KoszulComplex.Polynomial.FilteredCoefficientMaps
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.CategoryTheory.Endomorphism

/-!
# Actual coefficient endomorphisms and original polynomial Koszul quotient maps

A coefficient-ring endomorphism acts on the underlying additive complex of the original
polynomial Koszul complex. It is generally not linear over the coefficient ring. Its actual
integer-linear degree maps retain native module-end multiplication and the given augmentation
reader. The coefficient filtration quotients carry the same action.

The original exterior-coordinate projection to each actual filtration quotient is a chain
map. Its square with the coefficient action follows from the original basis and native
quotient projection formulas. All complexes and differentials are the existing original ones
or the native quotients earned from their actual filtration.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace KoszulComplex

universe u v

variable (R : Type u) [CommRing R] {I : Type v} [LinearOrder I]

local notation "P" => MvPolynomial I R
local notation "V" => I →₀ P
local notation "K" n => ⋀[P]^n V
local notation "C" n => Set.powersetCard I n →₀ P
local notation "F" n p => polynomialCoefficientFiltration (I := I) R n p

/-- The same original polynomial Koszul complex after forgetting its polynomial scalar action. -/
abbrev polynomialUnderlyingComplex : ChainComplex (AddCommGrpCat.{max u v}) ℕ :=
  ((forget₂ (ModuleCat.{max u v} P) (AddCommGrpCat.{max u v})).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj (polynomialComplex (I := I) R)

/-- The underlying differential is the original exterior Koszul differential. -/
theorem polynomialUnderlyingComplex_d_succ (n : ℕ) :
    (polynomialUnderlyingComplex (I := I) R).d (n + 1) n = AddCommGrpCat.ofHom
      (differential P V (finsuppFunctional P MvPolynomial.X) n).toAddMonoidHom := by
  change (forget₂ (ModuleCat.{max u v} P) (AddCommGrpCat.{max u v})).map
    ((complex P V (finsuppFunctional P MvPolynomial.X)).d (n + 1) n) = _
  rw [complex_d_succ]
  rfl

/-- The actual coefficient-ring endomorphism on the original underlying additive complex. -/
def polynomialUnderlyingEnd (f : R →+* R) :
    polynomialUnderlyingComplex (I := I) R ⟶ polynomialUnderlyingComplex R :=
  ChainComplex.ofHom
    (fun n => AddCommGrpCat.ofHom (polynomialExteriorBaseMap f n))
    (fun n => by
      rw [polynomialUnderlyingComplex_d_succ, polynomialUnderlyingComplex_d_succ]
      apply AddCommGrpCat.ext
      intro z
      change differential P V (finsuppFunctional P MvPolynomial.X) n
          (polynomialExteriorBaseMap f (n + 1) z) =
        polynomialExteriorBaseMap f n
          (differential P V (finsuppFunctional P MvPolynomial.X) n z)
      exact (polynomialExteriorBaseMap_differential f n z).symm)

/-- Every original degree component is the actual exterior coefficient map. -/
theorem polynomialUnderlyingEnd_f (f : R →+* R) (n : ℕ) :
    (polynomialUnderlyingEnd (I := I) R f).f n =
      AddCommGrpCat.ofHom (polynomialExteriorBaseMap f n) := rfl

/-- Coefficient identity is the identity of the whole original underlying complex. -/
theorem polynomialUnderlyingEnd_id :
    polynomialUnderlyingEnd (I := I) R (RingHom.id R) = 𝟙 (polynomialUnderlyingComplex R) := by
  apply HomologicalComplex.hom_ext
  intro n
  rw [polynomialUnderlyingEnd_f, HomologicalComplex.id_f, polynomialExteriorBaseMap_id]
  rfl

/-- The original whole-complex endomorphisms retain source-first coefficient composition. -/
theorem polynomialUnderlyingEnd_comp (f g : R →+* R) :
    polynomialUnderlyingEnd (I := I) R f ≫ polynomialUnderlyingEnd R g =
      polynomialUnderlyingEnd R (g.comp f) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply AddCommGrpCat.ext
  intro z
  change polynomialExteriorBaseMap g n (polynomialExteriorBaseMap f n z) =
    polynomialExteriorBaseMap (g.comp f) n z
  exact AddMonoidHom.congr_fun (polynomialExteriorBaseMap_comp f g n) z

/-- The whole-complex native end ring has the same multiplication as the coefficient end ring. -/
theorem polynomialUnderlyingEnd_mul (f g : R →+* R) :
    End.of (polynomialUnderlyingEnd (I := I) R (f.comp g)) =
      End.of (polynomialUnderlyingEnd R f) * End.of (polynomialUnderlyingEnd R g) :=
  congrArg End.of (polynomialUnderlyingEnd_comp R g f).symm

/-- Original degree maps agree with the native integer-linear module-end action. -/
theorem polynomialUnderlyingEnd_f_moduleEnd (f : R →+* R) (n : ℕ) :
    ((polynomialUnderlyingEnd (I := I) R f).f n).hom.toIntLinearMap =
      (polynomialExteriorBaseMap f n).toIntLinearMap := rfl

/-- Native module-end multiplication reads the actual whole-complex action in every degree. -/
theorem polynomialUnderlyingEnd_f_moduleEnd_mul (f g : R →+* R) (n : ℕ) :
    ((polynomialUnderlyingEnd (I := I) R (f.comp g)).f n).hom.toIntLinearMap =
      ((polynomialUnderlyingEnd R f).f n).hom.toIntLinearMap *
        ((polynomialUnderlyingEnd R g).f n).hom.toIntLinearMap := by
  rw [polynomialUnderlyingEnd_f_moduleEnd, polynomialUnderlyingEnd_f_moduleEnd,
    polynomialUnderlyingEnd_f_moduleEnd]
  exact polynomialExteriorBaseMap_intLinear_mul f g n

/-- The given original polynomial augmentation after the same forgetful functor. -/
abbrev polynomialUnderlyingAugmentation :=
  ((forget₂ (ModuleCat.{max u v} P) (AddCommGrpCat.{max u v})).mapHomologicalComplex
    (ComplexShape.down ℕ)).map (polynomialAugmentation (I := I) R)

/-- The original augmentation reads the actual coefficient action in exterior degree zero. -/
theorem polynomialUnderlyingAugmentation_action (f : R →+* R) (z : K 0) :
    ((polynomialUnderlyingAugmentation (I := I) R).f 0).hom
        (((polynomialUnderlyingEnd R f).f 0).hom z) =
      ULift.up (f (((polynomialUnderlyingAugmentation R).f 0).hom z).down) := by
  change ((polynomialAugmentation (I := I) R).f 0).hom
      (polynomialExteriorBaseMap f 0 z) =
    ULift.up (f (((polynomialAugmentation (I := I) R).f 0).hom z).down)
  exact polynomialAugmentation_baseMap f z

/-- The actual filtration quotient complex after forgetting its coefficient scalar action. -/
abbrev polynomialUnderlyingQuotientComplex (p : ℕ) :
    ChainComplex (AddCommGrpCat.{max u v}) ℕ :=
  ((forget₂ (ModuleCat.{max u v} R) (AddCommGrpCat.{max u v})).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj (polynomialCoefficientQuotientComplex (I := I) (R := R) p)

/-- The underlying quotient differential is the actual descended signed differential. -/
theorem polynomialUnderlyingQuotientComplex_d_succ (p n : ℕ) :
    (polynomialUnderlyingQuotientComplex (I := I) R p).d (n + 1) n = AddCommGrpCat.ofHom
      (polynomialCoefficientQuotientDifferential (R := R) (I := I) n p).toAddMonoidHom := by
  change (forget₂ (ModuleCat.{max u v} R) (AddCommGrpCat.{max u v})).map
    ((polynomialCoefficientQuotientComplex (I := I) (R := R) p).d (n + 1) n) = _
  rw [polynomialCoefficientQuotientComplex_d_succ]
  rfl

/-- The actual coefficient endomorphism acts on the same native filtration quotient complex. -/
def polynomialUnderlyingQuotientEnd (f : R →+* R) (p : ℕ) :
    polynomialUnderlyingQuotientComplex (I := I) R p ⟶ polynomialUnderlyingQuotientComplex R p :=
  ChainComplex.ofHom
    (fun n => AddCommGrpCat.ofHom (polynomialCoefficientQuotientMap f n p).toAddMonoidHom)
    (fun n => by
      rw [polynomialUnderlyingQuotientComplex_d_succ, polynomialUnderlyingQuotientComplex_d_succ]
      apply AddCommGrpCat.ext
      intro q
      exact (LinearMap.congr_fun (polynomialCoefficientQuotientMap_differential f n p) q).symm)

/-- The underlying quotient action retains its original native semilinear quotient map. -/
theorem polynomialUnderlyingQuotientEnd_f (f : R →+* R) (p n : ℕ) :
    (polynomialUnderlyingQuotientEnd (I := I) R f p).f n =
      AddCommGrpCat.ofHom (polynomialCoefficientQuotientMap f n p).toAddMonoidHom := rfl

/-- The actual original exterior-to-quotient projection as a whole chain map. -/
def polynomialUnderlyingQuotientProjection (p : ℕ) :
    polynomialUnderlyingComplex (I := I) R ⟶ polynomialUnderlyingQuotientComplex R p :=
  ChainComplex.ofHom
    (fun n => AddCommGrpCat.ofHom
      ((F n p).mkQ.toAddMonoidHom.comp (polynomialExteriorBasis R n).repr.toAddMonoidHom))
    (fun n => by
      rw [polynomialUnderlyingComplex_d_succ, polynomialUnderlyingQuotientComplex_d_succ]
      apply AddCommGrpCat.ext
      intro z
      change polynomialCoefficientQuotientDifferential n p
          ((F (n + 1) p).mkQ ((polynomialExteriorBasis R (n + 1)).repr z)) =
        (F n p).mkQ ((polynomialExteriorBasis R n).repr
          (differential P V (finsuppFunctional P MvPolynomial.X) n z))
      rw [polynomialCoefficientQuotientDifferential_mk, polynomialCoefficientDifferential_repr])

/-- Original quotient projection components retain the actual exterior chart and native π. -/
theorem polynomialUnderlyingQuotientProjection_f (p n : ℕ) :
    (polynomialUnderlyingQuotientProjection (I := I) R p).f n = AddCommGrpCat.ofHom
      ((F n p).mkQ.toAddMonoidHom.comp (polynomialExteriorBasis R n).repr.toAddMonoidHom) := rfl

/-- The original whole-complex quotient projection is natural for actual coefficient actions. -/
theorem polynomialUnderlyingQuotientProjection_naturality (f : R →+* R) (p : ℕ) :
    polynomialUnderlyingEnd (I := I) R f ≫ polynomialUnderlyingQuotientProjection R p =
      polynomialUnderlyingQuotientProjection R p ≫ polynomialUnderlyingQuotientEnd R f p := by
  apply HomologicalComplex.hom_ext
  intro n
  apply AddCommGrpCat.ext
  intro z
  change (F n p).mkQ ((polynomialExteriorBasis R n).repr (polynomialExteriorBaseMap f n z)) =
    polynomialCoefficientQuotientMap f n p ((F n p).mkQ ((polynomialExteriorBasis R n).repr z))
  rw [polynomialExteriorBaseMap_repr, polynomialCoefficientQuotientMap_mk]

end KoszulComplex
