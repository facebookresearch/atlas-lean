/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Functor.Derived.FunctorialResolutionHomReaders

/-!
# Ordinary reader values for arbitrary functors to types

An arbitrary functor E : H → Type sends an actual adapted comparison Iso to
an actual bijection of value types. Ordinary Hom reader evaluation therefore
has a closed value characteristic through the original comparison.

Values recover through the mapped inverse, retain actual resolution choices
and native coefficient maps, and are natural for arbitrary changes of the
value functor. No additivity, flatness, exactness or faithfulness of E is used.

Source: derived here.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits

universe uA vA uC vC uD vD uH vH uV

namespace CategoryTheory.Functor

variable {A : Type uA} [Category.{vA} A]
  {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D]
  {H : Type uH} [Category.{vH} H]
  {W₁ : MorphismProperty A} {W₂ : MorphismProperty C}
  (Φ : LocalizerMorphism W₁ W₂) [Φ.IsRightDerivabilityStructure]
  (T : C ⥤ H) [T.HasRightDerivedFunctor W₂]
  (L : C ⥤ D) [L.IsLocalization W₂] (h : Φ.Derives T)
  (E : H ⥤ Type uV)

/-- **The ordinary reader has its original comparison value characteristic.**

**Hypotheses.** Use independently universal A,C,D,H, actual Φ,T,L,h and
u : K → Φ(X) in W₂. E : H → Type is any functor. For actual f : Z → T(Φ(X))
and x in E(Z), E(reader_u f)(x) = E(d_u)(E(f)(x)).
No preservation property or faithfulness of E is assumed.

Source: derived here. -/
theorem totalRightDerivedResolutionHomReader_value
    (X : A) {K : C} (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (Z : H) (f : Z ⟶ T.obj (Φ.functor.obj X)) (x : E.obj Z) :
    letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
      isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
    E.map ((Iso.refl Z).homCongr
        (asIso (totalRightDerivedResolutionComparison T L W₂ u hu)) f) x =
      E.map (totalRightDerivedResolutionComparison T L W₂ u hu) (E.map f x) := by
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
  rw [totalRightDerivedResolutionHomReader_apply Φ T L h X u hu, E.map_comp]
  rfl

/-- **The inverse ordinary reader retains the inverse comparison on values.**

**Hypotheses.** Use actual Φ,T,L,h,u and arbitrary E above. For
g : Z → RT(L(K)) and x in E(Z), E(inverseReader_u g)(x) is
E(d_u⁻¹)(E(g)(x)). The inverse comparison is earned from Φ-derivability.

Source: derived here. -/
theorem totalRightDerivedResolutionHomReader_inverse_value
    (X : A) {K : C} (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (Z : H) (g : Z ⟶ (T.totalRightDerived L W₂).obj (L.obj K)) (x : E.obj Z) :
    letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
      isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
    E.map (((Iso.refl Z).homCongr
        (asIso (totalRightDerivedResolutionComparison T L W₂ u hu))).symm g) x =
      E.map (inv (totalRightDerivedResolutionComparison T L W₂ u hu)) (E.map g x) := by
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
  rw [totalRightDerivedResolutionHomReader_symm_apply Φ T L h X u hu, E.map_comp]
  rfl

/-- **Every actual model value is recovered through the mapped native inverse.**

**Hypotheses.** Use actual u and arbitrary E above. For x in E(T(Φ(X))),
first map by E(d_u) and then by E(d_u⁻¹). The result is x, using the actual
mapped Iso rather than a preservation or reflection hypothesis.

Source: derived here. -/
theorem totalRightDerivedResolutionModelValue_recover
    (X : A) {K : C} (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (x : E.obj (T.obj (Φ.functor.obj X))) :
    letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
      isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
    E.map (inv (totalRightDerivedResolutionComparison T L W₂ u hu))
      (E.map (totalRightDerivedResolutionComparison T L W₂ u hu) x) = x := by
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
  change (E.map (totalRightDerivedResolutionComparison T L W₂ u hu) ≫
    E.map (inv (totalRightDerivedResolutionComparison T L W₂ u hu))) x = x
  rw [← E.map_comp, IsIso.hom_inv_id, E.map_id]
  rfl

/-- **Every actual derived value is recovered in the opposite direction.**

**Hypotheses.** Use actual u and arbitrary E above. For y in E(RT(L(K))),
mapping by E(d_u⁻¹) and then E(d_u) gives y. This holds for arbitrary E.

Source: derived here. -/
theorem totalRightDerivedResolutionDerivedValue_recover
    (X : A) {K : C} (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (y : E.obj ((T.totalRightDerived L W₂).obj (L.obj K))) :
    letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
      isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
    E.map (totalRightDerivedResolutionComparison T L W₂ u hu)
      (E.map (inv (totalRightDerivedResolutionComparison T L W₂ u hu)) y) = y := by
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
  change (E.map (inv (totalRightDerivedResolutionComparison T L W₂ u hu)) ≫
    E.map (totalRightDerivedResolutionComparison T L W₂ u hu)) y = y
  rw [← E.map_comp, IsIso.inv_hom_id, E.map_id]
  rfl

/-- **An actual comparison value equation has the original-coordinate solution.**

**Hypotheses.** Use actual u and arbitrary E above, with x in E(T(Φ(X)))
and y in E(RT(L(K))). E(d_u)(x)=y exactly when x=E(d_u⁻¹)(y).
This is a value equality; no faithfulness of E is required.

Source: derived here. -/
theorem totalRightDerivedResolutionModelValue_eq_iff
    (X : A) {K : C} (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (x : E.obj (T.obj (Φ.functor.obj X)))
    (y : E.obj ((T.totalRightDerived L W₂).obj (L.obj K))) :
    letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
      isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
    E.map (totalRightDerivedResolutionComparison T L W₂ u hu) x = y ↔
      x = E.map (inv (totalRightDerivedResolutionComparison T L W₂ u hu)) y := by
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
  constructor
  · intro hx
    have h' := congrArg (E.map (inv (totalRightDerivedResolutionComparison T L W₂ u hu))) hx
    rw [totalRightDerivedResolutionModelValue_recover Φ T L h E X u hu] at h'
    exact h'
  · intro hx
    rw [hx]
    exact totalRightDerivedResolutionDerivedValue_recover Φ T L h E X u hu y

/-- **An actual choice change preserves every observed comparison value.**

**Hypotheses.** Use actual u : K → Φ(X), v : K → Φ(Y) in W₂ and their existing
choice χ. For x in E(T(Φ(X))), E(d_v)(E(χ.hom)(x)) = E(d_u)(x).
The observation functor E is arbitrary and the original choice is retained.

Source: derived here. -/
theorem totalRightDerivedResolutionModelValue_choice
    (X Y : A) {K : C}
    (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (v : K ⟶ Φ.functor.obj Y) (hv : W₂ v)
    (x : E.obj (T.obj (Φ.functor.obj X))) :
    E.map (totalRightDerivedResolutionComparison T L W₂ v hv)
        (E.map (totalRightDerivedResolutionChoiceIso Φ T L h X Y u hu v hv).hom x) =
      E.map (totalRightDerivedResolutionComparison T L W₂ u hu) x := by
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ u hu) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
  letI : IsIso (totalRightDerivedResolutionComparison T L W₂ v hv) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h Y v hv
  have hm := totalRightDerivedResolutionHomReader_choice Φ T L h X Y u hu v hv
    (T.obj (Φ.functor.obj X)) (𝟙 _)
  rw [totalRightDerivedResolutionHomReader_apply Φ T L h Y v hv,
    totalRightDerivedResolutionHomReader_apply Φ T L h X u hu,
    Category.id_comp, Category.id_comp] at hm
  have he := congrArg E.map hm
  rw [E.map_comp] at he
  exact congrFun he x

/-- **Every observed value retains the actual native coefficient square.**

**Hypotheses.** Use actual Φ,L,u and native T,T' with actual h,h',θ : T ⇒ T'.
For x in E(T(Φ(X))), E(d_u')(E(θ_Φ(X))(x)) =
E(δ_L(K))(E(d_u)(x)), where δ is the native derived coefficient.
Neither θ nor E is assumed invertible, additive, flat, exact or faithful.

Source: derived here. -/
theorem totalRightDerivedResolutionModelValue_coefficient
    (T' : C ⥤ H) [T'.HasRightDerivedFunctor W₂] (h' : Φ.Derives T') (θ : T ⟶ T')
    (X : A) {K : C} (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (x : E.obj (T.obj (Φ.functor.obj X))) :
    let δ := rightDerivedNatTrans (T.totalRightDerived L W₂) (T'.totalRightDerived L W₂)
      (T.totalRightDerivedUnit L W₂) (T'.totalRightDerivedUnit L W₂) W₂ θ
    E.map (totalRightDerivedResolutionComparison T' L W₂ u hu)
        (E.map (θ.app (Φ.functor.obj X)) x) =
      E.map (δ.app (L.obj K))
        (E.map (totalRightDerivedResolutionComparison T L W₂ u hu) x) := by
  let δ := rightDerivedNatTrans (T.totalRightDerived L W₂) (T'.totalRightDerived L W₂)
    (T.totalRightDerivedUnit L W₂) (T'.totalRightDerivedUnit L W₂) W₂ θ
  have he := congrArg E.map
    (totalRightDerivedResolutionComparison_coefficient_naturality T T' L θ u hu)
  rw [E.map_comp, E.map_comp] at he
  exact congrFun he x

/-- **Any change of value functor retains the original comparison classes.**

**Hypotheses.** E,E' : H → Type are arbitrary and β : E ⇒ E' is actual.
For actual u and x in E(T(Φ(X))), β_RT(L(K))(E(d_u)(x)) =
E'(d_u)(β_T(Φ(X))(x)). The only naturality used is β at the original d_u.

Source: derived here. -/
theorem totalRightDerivedResolutionModelValue_observer_naturality
    (E' : H ⥤ Type uV) (β : E ⟶ E')
    (X : A) {K : C} (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (x : E.obj (T.obj (Φ.functor.obj X))) :
    β.app ((T.totalRightDerived L W₂).obj (L.obj K))
        (E.map (totalRightDerivedResolutionComparison T L W₂ u hu) x) =
      E'.map (totalRightDerivedResolutionComparison T L W₂ u hu)
        (β.app (T.obj (Φ.functor.obj X)) x) :=
  congrFun (β.naturality (totalRightDerivedResolutionComparison T L W₂ u hu)) x

end CategoryTheory.Functor
