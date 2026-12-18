/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Functor.Derived.ResolutionHomReaderChoiceCoefficient

/-!
# Ordinary Hom readers on actual functorial resolution diagrams

The existing functorial resolution Iso is an actual Iso in the functor category.
Native HomCongr therefore reads whole natural transformations and has the same
pointwise characteristic as the ordinary adapted comparison.

Actual functorial choice changes and arbitrary coefficient transformations
retain these readers. Pulling along any independent indexing category preserves
the original point maps, source transformations and coefficient squares.
No new resolution Iso, Hom equivalence or derived-functor factory is constructed.

Source: derived here.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits

universe uA vA uC vC uD vD uH vH uJ vJ

namespace CategoryTheory.Functor

variable {A₀ : Type uA} [Category.{vA} A₀]
  {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D]
  {H : Type uH} [Category.{vH} H]
  {W₁ : MorphismProperty A₀} {W₂ : MorphismProperty C}
  (Φ : LocalizerMorphism W₁ W₂) [Φ.IsRightDerivabilityStructure]
  (T : C ⥤ H) [T.HasRightDerivedFunctor W₂]
  (L : C ⥤ D) [L.IsLocalization W₂] (h : Φ.Derives T)
  (S : C ⥤ A₀) (u : 𝟭 C ⟶ S ⋙ Φ.functor) (hu : ∀ X : C, W₂ (u.app X))

/-- **The existing functorial Iso reads an actual whole natural transformation.**

**Hypotheses.** A₀,C,D,H have independent worlds, Φ derives T, L localizes W₂,
and T has its native total right-derived functor. Supply actual S : C → A₀
and u : id_C ⇒ S;Φ with weak components. For Z : C → H and actual
f : Z ⇒ (S;Φ);T, the native HomCongr reader sends f to f;e_S.hom.
Its target is L;RT; e_S is the existing computed functorial resolution Iso.

Source: derived here. -/
theorem totalRightDerivedFunctorialHomReader_apply
    (Z : C ⥤ H) (f : Z ⟶ (S ⋙ Φ.functor) ⋙ T) :
    (Iso.refl Z).homCongr (totalRightDerivedFunctorialResolutionIso Φ T L h S u hu) f =
      f ≫ (totalRightDerivedFunctorialResolutionIso Φ T L h S u hu).hom := by
  change (𝟙 Z) ≫ f ≫ (totalRightDerivedFunctorialResolutionIso Φ T L h S u hu).hom = _
  rw [Category.id_comp]

/-- **The whole functorial reader retains the original pointwise comparison.**

**Hypotheses.** Use actual Φ,T,L,h,S,u above and f : Z ⇒ (S;Φ);T.
At actual X in C, the component of the whole reader is
HomCongr(id_Z(X),asIso d_u(X))(f_X). The point Iso is earned from Φ-derivability.

Source: derived here. -/
theorem totalRightDerivedFunctorialHomReader_app
    (Z : C ⥤ H) (f : Z ⟶ (S ⋙ Φ.functor) ⋙ T) (X : C) :
    letI : IsIso (totalRightDerivedResolutionComparison T L W₂ (u.app X) (hu X)) :=
      isIso_totalRightDerivedResolutionComparison_of_rightDerivability
        Φ T L h (S.obj X) (u.app X) (hu X)
    ((Iso.refl Z).homCongr
        (totalRightDerivedFunctorialResolutionIso Φ T L h S u hu) f).app X =
      (Iso.refl (Z.obj X)).homCongr
        (asIso (totalRightDerivedResolutionComparison T L W₂ (u.app X) (hu X))) (f.app X) := by
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ (u.app X) (hu X)) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability
      Φ T L h (S.obj X) (u.app X) (hu X)
  change f.app X ≫ totalRightDerivedResolutionComparison T L W₂ (u.app X) (hu X) =
    (𝟙 (Z.obj X)) ≫ f.app X ≫
      totalRightDerivedResolutionComparison T L W₂ (u.app X) (hu X)
  rw [Category.id_comp]

/-- **The ordinary natural-transformation source is retained by the whole reader.**

**Hypotheses.** Use actual Φ,T,L,h,S,u above. For arbitrary Z',Z : C → H,
a : Z' ⇒ Z and f : Z ⇒ (S;Φ);T, reading a;f gives a followed by the reader
of f. This is an equality of actual natural transformations to L;RT.

Source: derived here. -/
theorem totalRightDerivedFunctorialHomReader_precompose
    (Z' Z : C ⥤ H) (a : Z' ⟶ Z) (f : Z ⟶ (S ⋙ Φ.functor) ⋙ T) :
    (Iso.refl Z').homCongr
        (totalRightDerivedFunctorialResolutionIso Φ T L h S u hu) (a ≫ f) =
      a ≫ (Iso.refl Z).homCongr
        (totalRightDerivedFunctorialResolutionIso Φ T L h S u hu) f := by
  rw [totalRightDerivedFunctorialHomReader_apply Φ T L h S u hu,
    totalRightDerivedFunctorialHomReader_apply Φ T L h S u hu, Category.assoc]

/-- **An actual functorial choice change preserves the whole ordinary reader.**

**Hypotheses.** Use actual S,S' : C → A₀, weak natural u,v and their existing
canonical choice χ. For actual f : Z ⇒ (S;Φ);T, reading f;χ.hom with the
S' comparison gives reading f with S. No desired comparison Iso is input.

Source: derived here. -/
theorem totalRightDerivedFunctorialHomReader_choice
    (S' : C ⥤ A₀) (v : 𝟭 C ⟶ S' ⋙ Φ.functor) (hv : ∀ X : C, W₂ (v.app X))
    (Z : C ⥤ H) (f : Z ⟶ (S ⋙ Φ.functor) ⋙ T) :
    (Iso.refl Z).homCongr
        (totalRightDerivedFunctorialResolutionIso Φ T L h S' v hv)
        (f ≫ (totalRightDerivedFunctorialResolutionChoiceIso Φ T L h S S' u hu v hv).hom) =
      (Iso.refl Z).homCongr
        (totalRightDerivedFunctorialResolutionIso Φ T L h S u hu) f := by
  have hχ : (totalRightDerivedFunctorialResolutionChoiceIso Φ T L h S S' u hu v hv).hom ≫
      (totalRightDerivedFunctorialResolutionIso Φ T L h S' v hv).hom =
    (totalRightDerivedFunctorialResolutionIso Φ T L h S u hu).hom := by
    change ((totalRightDerivedFunctorialResolutionIso Φ T L h S u hu).hom ≫
        (totalRightDerivedFunctorialResolutionIso Φ T L h S' v hv).inv) ≫
        (totalRightDerivedFunctorialResolutionIso Φ T L h S' v hv).hom = _
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [totalRightDerivedFunctorialHomReader_apply Φ T L h S' v hv,
    totalRightDerivedFunctorialHomReader_apply Φ T L h S u hu, Category.assoc, hχ]

/-- **An arbitrary coefficient retains the whole functorial Hom reader.**

**Hypotheses.** Use actual Φ,S,u,L and derived T,T' with actual h,h', θ : T ⇒ T'.
For actual f : Z ⇒ (S;Φ);T, reading f;θ|(S;Φ) with T' gives the T reader of f
followed by δ|L, where δ is the native total-derived coefficient.
No additivity, exactness or invertibility of θ is assumed.

Source: derived here. -/
theorem totalRightDerivedFunctorialHomReader_coefficient
    (T' : C ⥤ H) [T'.HasRightDerivedFunctor W₂] (h' : Φ.Derives T')
    (θ : T ⟶ T') (Z : C ⥤ H) (f : Z ⟶ (S ⋙ Φ.functor) ⋙ T) :
    let δ := rightDerivedNatTrans (T.totalRightDerived L W₂) (T'.totalRightDerived L W₂)
      (T.totalRightDerivedUnit L W₂) (T'.totalRightDerivedUnit L W₂) W₂ θ
    (Iso.refl Z).homCongr
        (totalRightDerivedFunctorialResolutionIso Φ T' L h' S u hu)
        (f ≫ Functor.whiskerLeft (S ⋙ Φ.functor) θ) =
      (Iso.refl Z).homCongr
        (totalRightDerivedFunctorialResolutionIso Φ T L h S u hu) f ≫
        Functor.whiskerLeft L δ := by
  let δ := rightDerivedNatTrans (T.totalRightDerived L W₂) (T'.totalRightDerived L W₂)
    (T.totalRightDerivedUnit L W₂) (T'.totalRightDerivedUnit L W₂) W₂ θ
  apply NatTrans.ext'
  funext X
  change (f.app X ≫ θ.app (Φ.functor.obj (S.obj X))) ≫
      totalRightDerivedResolutionComparison T' L W₂ (u.app X) (hu X) =
    (f.app X ≫ totalRightDerivedResolutionComparison T L W₂ (u.app X) (hu X)) ≫
      δ.app (L.obj X)
  rw [Category.assoc,
    totalRightDerivedResolutionComparison_coefficient_naturality T T' L θ (u.app X) (hu X),
    ← Category.assoc]

variable {J : Type uJ} [Category.{vJ} J]

/-- **Any independent indexing functor retains the pointwise ordinary Hom reader.**

**Hypotheses.** J has independent object and morphism universes, A : J → C is
actual, and S,u are the actual functorial resolution data above. For actual
f : Z ⇒ A;((S;Φ);T), read through the native whisker of e_S.
At j, the result is f_j;d_u(A(j)), of type Z(j) → RT(L(A(j))).

Source: derived here. -/
theorem totalRightDerivedIndexedHomReader_app
    (A : J ⥤ C) (Z : J ⥤ H) (f : Z ⟶ A ⋙ ((S ⋙ Φ.functor) ⋙ T)) (j : J) :
    ((Iso.refl Z).homCongr
      (Functor.isoWhiskerLeft A (totalRightDerivedFunctorialResolutionIso Φ T L h S u hu))
      f).app j =
      f.app j ≫ totalRightDerivedResolutionComparison T L W₂ (u.app (A.obj j)) (hu (A.obj j)) := by
  change (𝟙 (Z.obj j)) ≫ f.app j ≫
      totalRightDerivedResolutionComparison T L W₂ (u.app (A.obj j)) (hu (A.obj j)) = _
  rw [Category.id_comp]

/-- **An actual change of independently indexed source diagram retains the reader square.**

**Hypotheses.** Use arbitrary J, actual A,B : J → C and σ : A ⇒ B,
with the same actual S,u,T,L,h above. For f : Z ⇒ A;((S;Φ);T), reading
f;σ|model with B gives the A reader of f followed by σ|(L;RT).
The naturality is that of the existing actual e_S.

Source: derived here. -/
theorem totalRightDerivedIndexedHomReader_source_naturality
    (A B : J ⥤ C) (σ : A ⟶ B) (Z : J ⥤ H)
    (f : Z ⟶ A ⋙ ((S ⋙ Φ.functor) ⋙ T)) :
    (Iso.refl Z).homCongr
        (Functor.isoWhiskerLeft B
          (totalRightDerivedFunctorialResolutionIso Φ T L h S u hu))
        (f ≫ Functor.whiskerRight σ ((S ⋙ Φ.functor) ⋙ T)) =
      (Iso.refl Z).homCongr
        (Functor.isoWhiskerLeft A
          (totalRightDerivedFunctorialResolutionIso Φ T L h S u hu)) f ≫
        Functor.whiskerRight σ (L ⋙ T.totalRightDerived L W₂) := by
  apply NatTrans.ext'
  funext j
  change (f.app j ≫ ((S ⋙ Φ.functor) ⋙ T).map (σ.app j)) ≫
      (totalRightDerivedFunctorialResolutionIso Φ T L h S u hu).hom.app (B.obj j) =
    (f.app j ≫ (totalRightDerivedFunctorialResolutionIso Φ T L h S u hu).hom.app
      (A.obj j)) ≫ (L ⋙ T.totalRightDerived L W₂).map (σ.app j)
  rw [Category.assoc,
    (totalRightDerivedFunctorialResolutionIso Φ T L h S u hu).hom.naturality (σ.app j),
    ← Category.assoc]

/-- **An independent indexing category retains arbitrary coefficient naturality.**

**Hypotheses.** Use J,A,S,u,L, native T,T' and actual θ,h,h' above.
For f : Z ⇒ A;((S;Φ);T), reading f;θ pulled along A and S;Φ with T'
equals the T reader followed by the native δ pulled along A;L.
No property of the indexing shape or additive coefficient is required.

Source: derived here. -/
theorem totalRightDerivedIndexedHomReader_coefficient
    (T' : C ⥤ H) [T'.HasRightDerivedFunctor W₂] (h' : Φ.Derives T') (θ : T ⟶ T')
    (A : J ⥤ C) (Z : J ⥤ H) (f : Z ⟶ A ⋙ ((S ⋙ Φ.functor) ⋙ T)) :
    let δ := rightDerivedNatTrans (T.totalRightDerived L W₂) (T'.totalRightDerived L W₂)
      (T.totalRightDerivedUnit L W₂) (T'.totalRightDerivedUnit L W₂) W₂ θ
    (Iso.refl Z).homCongr
        (Functor.isoWhiskerLeft A
          (totalRightDerivedFunctorialResolutionIso Φ T' L h' S u hu))
        (f ≫ Functor.whiskerLeft A (Functor.whiskerLeft (S ⋙ Φ.functor) θ)) =
      (Iso.refl Z).homCongr
        (Functor.isoWhiskerLeft A
          (totalRightDerivedFunctorialResolutionIso Φ T L h S u hu)) f ≫
        Functor.whiskerLeft A (Functor.whiskerLeft L δ) := by
  let δ := rightDerivedNatTrans (T.totalRightDerived L W₂) (T'.totalRightDerived L W₂)
    (T.totalRightDerivedUnit L W₂) (T'.totalRightDerivedUnit L W₂) W₂ θ
  apply NatTrans.ext'
  funext j
  change (f.app j ≫ θ.app (Φ.functor.obj (S.obj (A.obj j)))) ≫
      totalRightDerivedResolutionComparison T' L W₂ (u.app (A.obj j)) (hu (A.obj j)) =
    (f.app j ≫ totalRightDerivedResolutionComparison T L W₂
      (u.app (A.obj j)) (hu (A.obj j))) ≫ δ.app (L.obj (A.obj j))
  rw [Category.assoc,
    totalRightDerivedResolutionComparison_coefficient_naturality T T' L θ
      (u.app (A.obj j)) (hu (A.obj j)), ← Category.assoc]

/-- **An independent indexing category retains an actual functorial choice change.**

**Hypotheses.** Use J,A and actual S,S',u,v above with their existing χ.
The ordinary reader of f;χ pulled along A with S' equals the S reader of f.
Every indexing morphism and both original resolution units are retained.

Source: derived here. -/
theorem totalRightDerivedIndexedHomReader_choice
    (S' : C ⥤ A₀) (v : 𝟭 C ⟶ S' ⋙ Φ.functor) (hv : ∀ X : C, W₂ (v.app X))
    (A : J ⥤ C) (Z : J ⥤ H) (f : Z ⟶ A ⋙ ((S ⋙ Φ.functor) ⋙ T)) :
    (Iso.refl Z).homCongr
        (Functor.isoWhiskerLeft A
          (totalRightDerivedFunctorialResolutionIso Φ T L h S' v hv))
        (f ≫ Functor.whiskerLeft A
          (totalRightDerivedFunctorialResolutionChoiceIso Φ T L h S S' u hu v hv).hom) =
      (Iso.refl Z).homCongr
        (Functor.isoWhiskerLeft A
          (totalRightDerivedFunctorialResolutionIso Φ T L h S u hu)) f := by
  apply NatTrans.ext'
  funext j
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ (u.app (A.obj j)) (hu (A.obj j))) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h
      (S.obj (A.obj j)) (u.app (A.obj j)) (hu (A.obj j))
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ (v.app (A.obj j)) (hv (A.obj j))) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h
      (S'.obj (A.obj j)) (v.app (A.obj j)) (hv (A.obj j))
  change (f.app j ≫
      (totalRightDerivedResolutionChoiceIso Φ T L h (S.obj (A.obj j)) (S'.obj (A.obj j))
        (u.app (A.obj j)) (hu (A.obj j)) (v.app (A.obj j)) (hv (A.obj j))).hom) ≫
      totalRightDerivedResolutionComparison T L W₂ (v.app (A.obj j)) (hv (A.obj j)) =
    f.app j ≫ totalRightDerivedResolutionComparison T L W₂ (u.app (A.obj j)) (hu (A.obj j))
  simpa only [totalRightDerivedResolutionHomReader_apply Φ T L h] using
    totalRightDerivedResolutionHomReader_choice Φ T L h
      (S.obj (A.obj j)) (S'.obj (A.obj j)) (u.app (A.obj j)) (hu (A.obj j))
      (v.app (A.obj j)) (hv (A.obj j)) (Z.obj j) (f.app j)

end CategoryTheory.Functor
