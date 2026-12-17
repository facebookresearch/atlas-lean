/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.ComparisonAlongResolution
public import MathlibExt.CategoryTheory.Functor.Derived.ResolutionChoiceTransport

/-!
# Functorial models and their actual resolution choices

Let \(L:C\to D\) localize \(W_2\), and let \(\Phi:A\to C\) be a native
right-derivability structure deriving \(T:C\to H\). An actual functorial
resolution consists of \(S:C\to A\) and a natural map
\(u:\mathrm{Id}_C\Rightarrow\Phi\circ S\) whose components belong to \(W_2\).
The model functor \(T\circ\Phi\circ S\) is canonically isomorphic to
\(R T\circ L\), with its original maps and resolution components.

Two actual functorial choices have a canonical natural isomorphism of their
model functors. Three choices satisfy the cocycle identity. If an actual
natural lift \(\nu:\Phi\circ S\Rightarrow\Phi\circ S'\) satisfies
\(L(\nu_X)\circ L(u_X)=L(v_X)\), its image under \(T\) is exactly the
choice isomorphism. Equality is needed only after localization.

All four categories have independent object and morphism universes. The
right-derivability structure and inversion data construct the native derived
functor and unit isomorphisms; no comparison isomorphism is a hypothesis.

Source: derived here.
-/

@[expose] public noncomputable section

universe uA vA uC vC uD vD uH vH

namespace CategoryTheory.Functor

variable {A : Type uA} [Category.{vA} A]
  {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  {H : Type uH} [Category.{vH} H]
  {W₁ : MorphismProperty A} {W₂ : MorphismProperty C}

/-- **The actual functorial model computes the right-derived functor.**
The natural resolution \(u\) gives an isomorphism
\(T\circ\Phi\circ S\cong R T\circ L\). Its forward component at \(X\)
is the canonical comparison along the original map \(u_X\).

**Hypotheses.** \(\Phi:W_1\to W_2\) is a right-derivability structure,
\(L\) localizes \(W_2\), and \(\Phi\) derives \(T\). The functor \(S:C\to A\)
and natural \(u:\mathrm{Id}_C\Rightarrow\Phi\circ S\) are actual data with
\(u_X\in W_2\) for every \(X\). No index or term bound is required.

Source: derived here. -/
def totalRightDerivedFunctorialResolutionIso (Φ : LocalizerMorphism W₁ W₂)
    [Φ.IsRightDerivabilityStructure] (T : C ⥤ H) (L : C ⥤ D)
    [L.IsLocalization W₂] (h : Φ.Derives T) (S : C ⥤ A)
    (u : 𝟭 C ⟶ S ⋙ Φ.functor) (hu : ∀ X : C, W₂ (u.app X)) :
    letI : T.HasPointwiseRightDerivedFunctor W₂ := h.hasPointwiseRightDerivedFunctor;
    letI : T.HasRightDerivedFunctor W₂ :=
      T.hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor W₂;
    ((S ⋙ Φ.functor) ⋙ T) ≅ L ⋙ T.totalRightDerived L W₂ := by
  letI : T.HasPointwiseRightDerivedFunctor W₂ := h.hasPointwiseRightDerivedFunctor
  letI : T.HasRightDerivedFunctor W₂ :=
    T.hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor W₂
  letI (X : C) : IsIso (totalRightDerivedResolutionComparison T L W₂ (u.app X) (hu X)) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability
      Φ T L h (S.obj X) (u.app X) (hu X)
  refine NatIso.ofComponents (fun X =>
    asIso (totalRightDerivedResolutionComparison T L W₂ (u.app X) (hu X))) ?_
  intro X Y f
  have hSquare : u.app X ≫ (S ⋙ Φ.functor).map f = f ≫ u.app Y :=
    (u.naturality f).symm
  exact totalRightDerivedResolutionComparison_naturality T L W₂
    (u.app X) (hu X) (u.app Y) (hu Y) f ((S ⋙ Φ.functor).map f) hSquare

/-- **Two actual functorial resolutions have isomorphic models.** The
isomorphism is \(e_v^{-1}\circ e_u\), using their two native comparisons with
the same right-derived functor. The actual model-functor maps are retained.

**Hypotheses.** The native derivability data derive \(T\), \(L\) localizes
\(W_2\), and \(S,S',u,v\) are the displayed actual functorial resolutions,
with every component of \(u,v\) in \(W_2\).

Source: derived here. -/
def totalRightDerivedFunctorialResolutionChoiceIso (Φ : LocalizerMorphism W₁ W₂)
    [Φ.IsRightDerivabilityStructure] (T : C ⥤ H) (L : C ⥤ D)
    [L.IsLocalization W₂] (h : Φ.Derives T) (S S' : C ⥤ A)
    (u : 𝟭 C ⟶ S ⋙ Φ.functor) (hu : ∀ X : C, W₂ (u.app X))
    (v : 𝟭 C ⟶ S' ⋙ Φ.functor) (hv : ∀ X : C, W₂ (v.app X)) :
    ((S ⋙ Φ.functor) ⋙ T) ≅ ((S' ⋙ Φ.functor) ⋙ T) := by
  letI : T.HasPointwiseRightDerivedFunctor W₂ := h.hasPointwiseRightDerivedFunctor
  letI : T.HasRightDerivedFunctor W₂ :=
    T.hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor W₂
  exact totalRightDerivedFunctorialResolutionIso Φ T L h S u hu ≪≫
    (totalRightDerivedFunctorialResolutionIso Φ T L h S' v hv).symm

private theorem functorialChoice_app (Φ : LocalizerMorphism W₁ W₂)
    [Φ.IsRightDerivabilityStructure] (T : C ⥤ H) (L : C ⥤ D)
    [L.IsLocalization W₂] (h : Φ.Derives T) (S S' : C ⥤ A)
    (u : 𝟭 C ⟶ S ⋙ Φ.functor) (hu : ∀ X : C, W₂ (u.app X))
    (v : 𝟭 C ⟶ S' ⋙ Φ.functor) (hv : ∀ X : C, W₂ (v.app X)) (X : C) :
    (totalRightDerivedFunctorialResolutionChoiceIso Φ T L h S S' u hu v hv).app X =
      totalRightDerivedResolutionChoiceIso Φ T L h (S.obj X) (S'.obj X)
        (u.app X) (hu X) (v.app X) (hv X) := by
  letI : T.HasPointwiseRightDerivedFunctor W₂ := h.hasPointwiseRightDerivedFunctor
  letI : T.HasRightDerivedFunctor W₂ :=
    T.hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor W₂
  apply Iso.ext
  rfl

/-- **An actual localized natural lift identifies the model isomorphism.**
If \(L(\nu_X)\circ L(u_X)=L(v_X)\) for every \(X\), the forward model
choice map is \(T(\nu)\), with the original components of \(\nu\).

**Hypotheses.** The native derivability data derive \(T\), \(L\) localizes
\(W_2\), \(S,S',u,v\) are actual functorial resolutions, and \(\nu\) is the
displayed natural transformation between their source model functors. Its
resolution square need commute only after localization.

Source: derived here. -/
theorem totalRightDerivedFunctorialResolutionChoiceIso_hom_eq_whiskerRight
    (Φ : LocalizerMorphism W₁ W₂) [Φ.IsRightDerivabilityStructure]
    (T : C ⥤ H) (L : C ⥤ D) [L.IsLocalization W₂] (h : Φ.Derives T)
    (S S' : C ⥤ A) (u : 𝟭 C ⟶ S ⋙ Φ.functor) (hu : ∀ X, W₂ (u.app X))
    (v : 𝟭 C ⟶ S' ⋙ Φ.functor) (hv : ∀ X, W₂ (v.app X))
    (ν : S ⋙ Φ.functor ⟶ S' ⋙ Φ.functor)
    (hLift : ∀ X : C, L.map (u.app X) ≫ L.map (ν.app X) = L.map (v.app X)) :
    (totalRightDerivedFunctorialResolutionChoiceIso Φ T L h S S' u hu v hv).hom =
      CategoryTheory.Functor.whiskerRight ν T := by
  apply NatTrans.ext'
  funext X
  change ((totalRightDerivedFunctorialResolutionChoiceIso
    Φ T L h S S' u hu v hv).app X).hom = T.map (ν.app X)
  rw [functorialChoice_app Φ T L h S S' u hu v hv X]
  exact totalRightDerivedResolutionChoiceIso_hom_eq_map_of_localized_lift
    Φ T L h (S.obj X) (S'.obj X) (u.app X) (hu X) (v.app X) (hv X)
    (ν.app X) (hLift X)

/-- **Identity functorial choice.** Comparing one actual natural resolution
with itself gives the identity natural isomorphism of its model functor.

**Hypotheses.** The native derivability data derive \(T\), \(L\) localizes
\(W_2\), and \(S,u\) are the actual functorial resolution with \(u_X\in W_2\).

Source: derived here. -/
theorem totalRightDerivedFunctorialResolutionChoiceIso_self
    (Φ : LocalizerMorphism W₁ W₂) [Φ.IsRightDerivabilityStructure]
    (T : C ⥤ H) (L : C ⥤ D) [L.IsLocalization W₂] (h : Φ.Derives T)
    (S : C ⥤ A) (u : 𝟭 C ⟶ S ⋙ Φ.functor) (hu : ∀ X, W₂ (u.app X)) :
    totalRightDerivedFunctorialResolutionChoiceIso Φ T L h S S u hu u hu =
      Iso.refl ((S ⋙ Φ.functor) ⋙ T) := by
  apply Iso.ext
  apply NatTrans.ext'
  funext X
  change ((totalRightDerivedFunctorialResolutionChoiceIso
    Φ T L h S S u hu u hu).app X).hom = 𝟙 (T.obj (Φ.functor.obj (S.obj X)))
  rw [functorialChoice_app Φ T L h S S u hu u hu X,
    totalRightDerivedResolutionChoiceIso_self Φ T L h (S.obj X) (u.app X) (hu X)]
  rfl

/-- **Cocycle for three actual functorial choices.** The composite of the
choice maps from \(S\) to \(S'\) and from \(S'\) to \(S''\) is the map from
\(S\) to \(S''\). All original natural resolution maps remain in the statement.

**Hypotheses.** The native derivability data derive \(T\), \(L\) localizes
\(W_2\), and the three actual resolution functors and natural maps have
components in \(W_2\). No unbounded replacement factory is assumed.

Source: derived here. -/
theorem totalRightDerivedFunctorialResolutionChoiceIso_cocycle
    (Φ : LocalizerMorphism W₁ W₂) [Φ.IsRightDerivabilityStructure]
    (T : C ⥤ H) (L : C ⥤ D) [L.IsLocalization W₂] (h : Φ.Derives T)
    (S S' S'' : C ⥤ A) (u : 𝟭 C ⟶ S ⋙ Φ.functor) (hu : ∀ X, W₂ (u.app X))
    (v : 𝟭 C ⟶ S' ⋙ Φ.functor) (hv : ∀ X, W₂ (v.app X))
    (w : 𝟭 C ⟶ S'' ⋙ Φ.functor) (hw : ∀ X, W₂ (w.app X)) :
    totalRightDerivedFunctorialResolutionChoiceIso Φ T L h S S' u hu v hv ≪≫
        totalRightDerivedFunctorialResolutionChoiceIso Φ T L h S' S'' v hv w hw =
      totalRightDerivedFunctorialResolutionChoiceIso Φ T L h S S'' u hu w hw := by
  apply Iso.ext
  apply NatTrans.ext'
  funext X
  change ((totalRightDerivedFunctorialResolutionChoiceIso
    Φ T L h S S' u hu v hv).app X).hom ≫
      ((totalRightDerivedFunctorialResolutionChoiceIso
        Φ T L h S' S'' v hv w hw).app X).hom =
    ((totalRightDerivedFunctorialResolutionChoiceIso Φ T L h S S'' u hu w hw).app X).hom
  rw [functorialChoice_app Φ T L h S S' u hu v hv X,
    functorialChoice_app Φ T L h S' S'' v hv w hw X,
    functorialChoice_app Φ T L h S S'' u hu w hw X]
  exact congrArg Iso.hom (totalRightDerivedResolutionChoiceIso_cocycle Φ T L h
    (S.obj X) (S'.obj X) (S''.obj X) (u.app X) (hu X) (v.app X) (hv X)
    (w.app X) (hw X))

end CategoryTheory.Functor
