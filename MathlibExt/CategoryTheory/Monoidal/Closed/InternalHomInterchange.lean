/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.Closed.GlobalElements

/-!
# Interchange for individually closed objects

A braiding exchanges the two tensor parameters. Its native adjunction mate
exchanges iterated internal Homs. Neither tensor composite needs a chosen
closed structure, and no closedness of unrelated objects is used.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.MonoidalClosed

open Category MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The associator-dressed inverse braiding between the two iterated tensor-left
functors in a braided monoidal category. -/
def tensorInterchange (A B : C) :
    tensorLeft A ⋙ tensorLeft B ≅ tensorLeft B ⋙ tensorLeft A :=
  (tensorLeftTensor B A).symm ≪≫
    (tensoringLeft C).mapIso (β_ A B).symm ≪≫ tensorLeftTensor A B

/-- For individually closed `A` and `B` in a braided monoidal category, the
natural isomorphism `[B, [A, -]] ≅ [A, [B, -]]`. It is the native adjunction mate
of the associator-dressed inverse braiding, with the opposite mate as inverse. -/
def ihomInterchange (A B : C) [Closed A] [Closed B] :
    ihom A ⋙ ihom B ≅ ihom B ⋙ ihom A :=
  conjugateIsoEquiv ((ihom.adjunction B).comp (ihom.adjunction A))
    ((ihom.adjunction A).comp (ihom.adjunction B)) (tensorInterchange A B)

/-- For closed `A` and `B`, double uncurrying the forward interchange on any
parameterized element `p : P ⟶ [B, [A, X]]` equals double uncurrying `p`
preceded by the associator-dressed inverse braiding `B ⊗ (A ⊗ P) ⟶ A ⊗ (B ⊗ P)`. -/
theorem ihomInterchange_hom_uncurry (A B : C) [Closed A] [Closed B] {P X : C}
    (p : P ⟶ (ihom B).obj ((ihom A).obj X)) :
    uncurry (uncurry (p ≫ (ihomInterchange A B).hom.app X)) =
      (α_ B A P).inv ≫ (β_ A B).inv ▷ P ≫ (α_ A B P).hom ≫
        uncurry (uncurry p) := by
  have hc := conjugateEquiv_counit
    ((ihom.adjunction B).comp (ihom.adjunction A))
    ((ihom.adjunction A).comp (ihom.adjunction B))
    (tensorInterchange A B).hom X
  have hp := (tensorInterchange A B).hom.naturality p
  rw [Adjunction.comp_counit_app, Adjunction.comp_counit_app] at hc
  change B ◁ (A ◁ (ihomInterchange A B).hom.app X) ≫
      (B ◁ (ihom.ev A).app ((ihom B).obj X) ≫ (ihom.ev B).app X) =
    (tensorInterchange A B).hom.app ((ihom B).obj ((ihom A).obj X)) ≫
      (A ◁ (ihom.ev B).app ((ihom A).obj X) ≫ (ihom.ev A).app X) at hc
  change B ◁ (A ◁ p) ≫ (tensorInterchange A B).hom.app _ =
    (tensorInterchange A B).hom.app P ≫ A ◁ (B ◁ p) at hp
  rw [uncurry_natural_left, uncurry_natural_left]
  simp only [uncurry_eq, whiskerLeft_comp, Category.assoc]
  rw [hc]
  rw [← Category.assoc, hp, Category.assoc]
  simp [tensorInterchange]

/-- For closed `A` and `B`, double uncurrying the inverse interchange on
`p : P ⟶ [A, [B, X]]` is double uncurrying `p` preceded by the
associator-dressed forward braiding `A ⊗ (B ⊗ P) ⟶ B ⊗ (A ⊗ P)`. -/
theorem ihomInterchange_inv_uncurry (A B : C) [Closed A] [Closed B] {P X : C}
    (p : P ⟶ (ihom A).obj ((ihom B).obj X)) :
    uncurry (uncurry (p ≫ (ihomInterchange A B).inv.app X)) =
      (α_ A B P).inv ≫ (β_ A B).hom ▷ P ≫ (α_ B A P).hom ≫
        uncurry (uncurry p) := by
  have h := ihomInterchange_hom_uncurry A B (p ≫ (ihomInterchange A B).inv.app X)
  simp only [Category.assoc, Iso.inv_hom_id_app] at h
  dsimp only [Functor.comp_obj] at h
  simp only [Category.comp_id] at h
  have hh := congrArg (fun q ↦
    ((tensorInterchange A B).inv.app P) ≫ q) h
  simpa [tensorInterchange, Category.assoc] using hh.symm

/-- With only `A` and `D` closed, transpose interchanges based families
`γ : D ⟶ [A, X]` satisfying `z ≫ γ = b` with maps `V : A ⟶ [D, X]`
whose uncurried restriction is `(z ▷ A) ≫ uncurry V = (β_ A P).inv ≫ uncurry b`.
Here the probe `P`, arrow `z : P ⟶ D`, and base family `b : P ⟶ [A, X]`
are arbitrary; no infinitesimal or unit-shaped assumption is imposed. -/
def basedInterchangeEquiv (A D X : C) [Closed A] [Closed D]
    {P : C} (z : P ⟶ D) (b : P ⟶ (ihom A).obj X) :
    {γ : D ⟶ (ihom A).obj X // z ≫ γ = b} ≃
      {V : A ⟶ (ihom D).obj X //
        z ▷ A ≫ uncurry V = (β_ A P).inv ≫ uncurry b} := by
  let e : (D ⟶ (ihom A).obj X) ≃ (A ⟶ (ihom D).obj X) :=
    ((ihom.adjunction A).homEquiv D X).symm.trans
      (((β_ A D).homCongr (Iso.refl X)).trans ((ihom.adjunction D).homEquiv A X))
  refine e.subtypeEquiv (fun γ ↦ ?_)
  have he : uncurry (e γ) = (β_ A D).inv ≫ uncurry γ := by
    dsimp only [e, Equiv.trans_apply, Iso.homCongr, Iso.refl_hom, Category.comp_id]
    change uncurry (curry ((β_ A D).inv ≫ uncurry γ ≫ 𝟙 X)) = _
    rw [uncurry_curry, Category.comp_id]
  rw [he, ← Category.assoc, BraidedCategory.braiding_inv_naturality_left,
    Category.assoc, ← uncurry_natural_left, cancel_epi, uncurry_injective.eq_iff]

/-- In a braided monoidal category, the tensor interchange square for a
map `f : B ⟶ B'` commutes with changing its outer tensor parameter. -/
@[reassoc]
theorem tensorInterchange_natural_right (A : C) {B B' : C} (f : B ⟶ B') (P : C) :
    f ▷ (A ⊗ P) ≫ (tensorInterchange A B').hom.app P =
      (tensorInterchange A B).hom.app P ≫ A ◁ (f ▷ P) := by
  simp only [tensorInterchange, Iso.trans_hom, NatTrans.comp_app,
    Iso.symm_hom, tensorLeftTensor_inv_app, Functor.mapIso_hom, curriedTensor_map_app,
    tensorLeftTensor_hom_app]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    BraidedCategory.braiding_inv_naturality_left, comp_whiskerRight_assoc,
    associator_naturality_middle]
  simp only [Category.assoc]

/-- For closed `A`, `B`, and `B'`, interchange commutes with internal
precomposition by `f : B ⟶ B'` in its outer source variable: restricting
`[B', [A, X]]` and then interchanging agrees with interchanging first and
restricting the inner `[B', X]`. -/
@[reassoc]
theorem ihomInterchange_hom_pre (A : C) [Closed A] {B B' : C}
    [Closed B] [Closed B'] (f : B ⟶ B') (X : C) :
    (pre f).app ((ihom A).obj X) ≫ (ihomInterchange A B).hom.app X =
      (ihomInterchange A B').hom.app X ≫ (ihom A).map ((pre f).app X) := by
  apply uncurry_injective
  apply uncurry_injective
  rw [uncurry_natural_right, uncurry_pre_app]
  rw [ihomInterchange_hom_uncurry]
  have hh := ihomInterchange_hom_uncurry A B'
    (𝟙 ((ihom B').obj ((ihom A).obj X)))
  simp only [Category.id_comp] at hh
  rw [hh, uncurry_pre, uncurry_natural_left]
  rw [← uncurry_id_eq_ev B' ((ihom A).obj X)]
  simpa only [Category.assoc, tensorInterchange, Iso.trans_hom,
    NatTrans.comp_app, Iso.symm_hom, tensorLeftTensor_inv_app,
    Functor.mapIso_hom, curriedTensor_map_app, tensorLeftTensor_hom_app,
    Functor.comp_obj] using
    (tensorInterchange_natural_right A f _).symm =≫
      uncurry (uncurry (𝟙 ((ihom B').obj ((ihom A).obj X))))

/-- For individually closed `A` and `B`, the global-element interchange
has the explicit formula: after decoding the global element and uncurrying,
it is precomposition of the decoded original family by `(β_ A B).inv`.
No closed structure on the tensor unit is needed. -/
theorem uncurry_uncurry'_ihomInterchange (A B : C) [Closed A] [Closed B] {X : C}
    (p : 𝟙_ C ⟶ (ihom B).obj ((ihom A).obj X)) :
    uncurry (uncurry' (p ≫ (ihomInterchange A B).hom.app X)) =
      (β_ A B).inv ≫ uncurry (uncurry' p) := by
  simp only [uncurry']
  rw [uncurry_natural_left, ihomInterchange_hom_uncurry, uncurry_natural_left]
  have hc : B ◁ (ρ_ A).inv ≫
      ((α_ B A (𝟙_ C)).inv ≫ (β_ A B).inv ▷ (𝟙_ C) ≫ (α_ A B (𝟙_ C)).hom) =
      (β_ A B).inv ≫ A ◁ (ρ_ B).inv := by
    simp
  simpa only [Category.assoc] using hc =≫ uncurry (uncurry p)

/-- For individually closed `A` and `B`, decoding a global internal-Hom
interchange is uncurry, inverse braiding, then curry. -/
theorem uncurry'_ihomInterchange (A B : C) [Closed A] [Closed B] {X : C}
    (p : 𝟙_ C ⟶ (ihom B).obj ((ihom A).obj X)) :
    uncurry' (p ≫ (ihomInterchange A B).hom.app X) =
      curry ((β_ A B).inv ≫ uncurry (uncurry' p)) := by
  apply uncurry_injective
  rw [uncurry_uncurry'_ihomInterchange, uncurry_curry]

/-- For closed `A`, `P`, and tensor unit and `e : P ≅ 𝟙_ C`, encoding
`f : A ⟶ X` as a `P`-point and exchanging its source factors has the same
uncurried value as `f` followed by the inverse comparison `X ⟶ [P, X]`. -/
theorem pointedBase_uncurry {A P X : C} [Closed A] [Closed P] [Closed (𝟙_ C)]
    (e : P ≅ 𝟙_ C) (f : A ⟶ X) :
    uncurry (f ≫ (pointedIhomIso e).inv.app X) =
      (β_ A P).inv ≫ uncurry (pointedHomEquiv A X e f) := by
  have hp : pointedHomEquiv A X e f = e.hom ≫ curry' f := by
    simp [pointedHomEquiv, Iso.homCongr]
  rw [hp, uncurry_natural_left, pointedIhomIso_inv_uncurry,
    uncurry_natural_left, curry', uncurry_curry]
  rw [← BraidedCategory.braiding_inv_naturality_left_assoc]
  rw [whisker_exchange_assoc, leftUnitor_naturality]
  simp

/-- For individually closed `A`, `D`, `P`, and tensor unit, and a chosen
`e : P ≅ 𝟙_ C`, the based families `γ : D ⟶ [A, X]` with
`z ≫ γ = e.hom ≫ curry' f` are equivalent to families `V : A ⟶ [D, X]`
with `V ≫ (pre z).app X ≫ (pointedIhomIso e).hom.app X = f`.
The equivalence is uncurry, inverse braiding, then curry; the reverse
map uses the inverse bijection. The supplied `z : P ⟶ D` is arbitrary. -/
def basedPointedInterchangeEquiv (A D X : C) [Closed A] [Closed D]
    {P : C} [Closed P] [Closed (𝟙_ C)] (z : P ⟶ D) (e : P ≅ 𝟙_ C) (f : A ⟶ X) :
    {γ : D ⟶ (ihom A).obj X // z ≫ γ = pointedHomEquiv A X e f} ≃
      {V : A ⟶ (ihom D).obj X //
        V ≫ (pre z).app X ≫ (pointedIhomIso e).hom.app X = f} :=
  (basedInterchangeEquiv A D X z (pointedHomEquiv A X e f)).trans <|
    (Equiv.refl (A ⟶ (ihom D).obj X)).subtypeEquiv (fun V ↦ by
      rw [← pointedBase_uncurry e f, ← uncurry_pre_app, uncurry_injective.eq_iff]
      dsimp only [Equiv.refl_apply]
      constructor
      · intro h
        rw [← Category.assoc, h]
        simp
      · intro h
        apply (cancel_mono ((pointedIhomIso e).hom.app X)).1
        simp only [Category.assoc, Iso.inv_hom_id_app]
        exact h.trans (Category.comp_id f).symm)

end CategoryTheory.MonoidalClosed
