/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CochainComplex.InjectiveTailResolution
public import MathlibExt.Algebra.Homology.CochainComplex.ShiftHomologyPointwise
public import MathlibExt.Algebra.Homology.Embedding.MapRestriction
public import Mathlib.CategoryTheory.Abelian.RightDerived
public meta import Lean.Elab.Tactic.Omega

/-!
# Right-derived computation from an exact injective cochain tail

An integer cochain complex of injectives, exact above `b`, supplies an
injective resolution of its actual cycle object in degree `b`. We use
the native signed shift, the existing nonnegative-tail resolution, and
the canonical cycle comparison; its augmentation is the original cycle
inclusion under the native degree-zero component isomorphism.

For an additive functor, positive-degree restriction homology and native
shift commutation identify the homology in degree `b + p` with the
ordinary `p`th right-derived functor of the degree-`b` cycle object.
There is no restriction on the negative degrees of the original complex.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD

namespace CochainComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]

/-- Degree-zero cycles of the signed shift are the original degree-`b` cycles. -/
def translatedCyclesIso (J : CochainComplex C ℤ) (b : ℤ) :
    (J⟦b⟧).cycles 0 ≅ J.cycles b :=
  cast (congrArg (fun r ↦ (J⟦b⟧).cycles 0 ≅ J.cycles r) (zero_add b))
    (shiftCyclesIso J b 0)

/-- Exactness above `b` transports to strictly positive degrees of the signed shift. -/
lemma translated_exact_positive (J : CochainComplex C ℤ) (b : ℤ)
    (hExact : ∀ q : ℤ, b < q → J.ExactAt q) (q : ℤ) (hq : 0 < q) :
    (J⟦b⟧).ExactAt q := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact (hExact (b + q) (by omega)).isZero_homology.of_iso
    ((ShiftSequence.shiftIso C b q (b + q) rfl).app J)

/-- The signed nonnegative tail starting at `b`, augmented by the actual
degree-`b` cycle object, is an injective resolution when the original
complex is exact above `b` and degreewise injective. -/
def injectiveResolutionOfExactAbove (J : CochainComplex C ℤ)
    [∀ q : ℤ, Injective (J.X q)] (b : ℤ)
    (hExact : ∀ q : ℤ, b < q → J.ExactAt q) :
    InjectiveResolution (J.cycles b) := by
  letI : ∀ q : ℤ, Injective ((J⟦b⟧).X q) := fun q =>
    inferInstanceAs (Injective (J.X (q + b)))
  let I := injectiveResolutionOfExactPositiveDegrees (J⟦b⟧)
    (translated_exact_positive J b hExact)
  exact
    { cocomplex := I.cocomplex
      injective := I.injective
      ι := (single₀ C).map (translatedCyclesIso J b).inv ≫ I.ι
      quasiIso := by infer_instance }

/-- No new resolution is chosen: the cocomplex is the restriction of the
native signed shift of the given complex. -/
@[simp]
lemma injectiveResolutionOfExactAbove_cocomplex (J : CochainComplex C ℤ)
    [∀ q : ℤ, Injective (J.X q)] (b : ℤ)
    (hExact : ∀ q : ℤ, b < q → J.ExactAt q) :
    (injectiveResolutionOfExactAbove J b hExact).cocomplex =
      (J⟦b⟧).restriction ComplexShape.embeddingUpNat := rfl

/-- After the native component identification in degree zero, the
augmentation is precisely the original cycle inclusion. -/
@[reassoc]
lemma injectiveResolutionOfExactAbove_ι_f_zero_comp (J : CochainComplex C ℤ)
    [∀ q : ℤ, Injective (J.X q)] (b : ℤ)
    (hExact : ∀ q : ℤ, b < q → J.ExactAt q) :
    (injectiveResolutionOfExactAbove J b hExact).ι.f 0 ≫
        (J.shiftFunctorObjXIso b 0 b (by simp)).hom = J.iCycles b := by
  letI : ∀ q : ℤ, Injective ((J⟦b⟧).X q) := fun q =>
    inferInstanceAs (Injective (J.X (q + b)))
  dsimp only [injectiveResolutionOfExactAbove]
  simp only [HomologicalComplex.comp_f, single₀_map_f_zero,
    injectiveResolutionOfExactPositiveDegrees_ι_f_zero]
  have htransport (r : ℤ) (hr : 0 + b = r) :
      (cast (congrArg (fun t ↦ (J⟦b⟧).cycles 0 ≅ J.cycles t) hr)
        (shiftCyclesIso J b 0)).inv ≫ (J⟦b⟧).iCycles 0 ≫
        (J.XIsoOfEq hr).hom = J.iCycles r := by
    cases hr
    change (shiftCyclesIso J b 0).inv ≫
      (J⟦b⟧).iCycles 0 ≫ 𝟙 (J.X (0 + b)) = J.iCycles (0 + b)
    exact (congrArg (fun a ↦ (shiftCyclesIso J b 0).inv ≫ a)
      (Category.comp_id ((J⟦b⟧).iCycles 0))).trans (shiftCyclesIso_inv_iCycles J b 0)
  change ((translatedCyclesIso J b).inv ≫ (J⟦b⟧).iCycles 0) ≫
    (J.XIsoOfEq (zero_add b)).hom = J.iCycles b
  exact (Category.assoc (translatedCyclesIso J b).inv ((J⟦b⟧).iCycles 0)
    (J.XIsoOfEq (zero_add b)).hom).trans (htransport b (zero_add b))

end CochainComplex

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive]

/-- Image cohomology of the signed nonnegative tail is original image cohomology. -/
def mapTranslatedTailHomologyIso (J : CochainComplex C ℤ) (b : ℤ) (k : ℕ) :
    ((F.mapHomologicalComplex (.up ℕ)).obj
      ((J⟦b⟧).restriction ComplexShape.embeddingUpNat)).homology (k + 1) ≅
        ((F.mapHomologicalComplex (.up ℤ)).obj J).homology (b + ((k + 1 : ℕ) : ℤ)) :=
  (HomologicalComplex.homologyFunctor D (.up ℕ) (k + 1)).mapIso
      ((HomologicalComplex.restrictionFunctorCompMapIso
        ComplexShape.embeddingUpNat F).app (J⟦b⟧)) ≪≫
    ((F.mapHomologicalComplex (.up ℤ)).obj (J⟦b⟧)).restrictionHomologyIso
      ComplexShape.embeddingUpNat k (k + 1) (k + 2) (by simp) (by simp)
      (i' := (k : ℤ)) (j' := ((k + 1 : ℕ) : ℤ)) (k' := ((k + 2 : ℕ) : ℤ))
      rfl rfl rfl (by simp) (by simp [add_assoc]) ≪≫
    (HomologicalComplex.homologyFunctor D (.up ℤ) ((k + 1 : ℕ) : ℤ)).mapIso
      ((F.mapCochainComplexShiftIso b).app J) ≪≫
    ((CochainComplex.ShiftSequence.shiftIso D b ((k + 1 : ℕ) : ℤ)
      (b + ((k + 1 : ℕ) : ℤ)) rfl).app ((F.mapHomologicalComplex (.up ℤ)).obj J))

variable [HasInjectiveResolutions C]

/-- For a degreewise-injective integer cochain complex exact above `b`,
the homology of its image in positive offset `p` computes the ordinary
right-derived functor on the actual degree-`b` cycle object. Only
additivity of the functor is needed. -/
def mapHomologyIsoRightDerivedCyclesOfExactTail (J : CochainComplex C ℤ)
    [∀ q : ℤ, Injective (J.X q)] (b : ℤ)
    (hExact : ∀ q : ℤ, b < q → J.ExactAt q) (p : ℕ) (hp : 0 < p) :
    ((F.mapHomologicalComplex (.up ℤ)).obj J).homology (b + (p : ℤ)) ≅
      (F.rightDerived p).obj (J.cycles b) := by
  cases p with
  | zero => exact False.elim ((Nat.lt_irrefl 0) hp)
  | succ k =>
      let I := CochainComplex.injectiveResolutionOfExactAbove J b hExact
      exact (mapTranslatedTailHomologyIso F J b k).symm ≪≫
        (I.isoRightDerivedObj F (k + 1)).symm

end CategoryTheory.Functor
