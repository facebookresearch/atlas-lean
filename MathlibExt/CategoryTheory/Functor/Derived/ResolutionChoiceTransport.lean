/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.ComparisonAlongResolution

/-!
# Transport between actual right-derived resolution choices

Let \(L:C\to D\) localize \(W_2\), and let \(\Phi:A\to C\) be a native
right-derivability structure for \(W_1,W_2\). Suppose \(T\circ\Phi\) inverts
\(W_1\). For actual maps \(u:K\to\Phi(X)\), \(v:K'\to\Phi(Y)\) in \(W_2\),
the canonical comparisons \(c_u,c_v\) give the model map
\(t_f=c_v^{-1}\circ R T(L(f))\circ c_u\) for every \(f:K\to K'\).

These maps preserve identities and composition. A real lift \(g\) agrees
with \(t_f\) whenever its resolution square commutes after localization;
strict equality before localization is unnecessary. Two lifts with the same
localized map have the same image under \(T\). Two choices over one \(K\)
give canonical isomorphisms, and three choices satisfy the cocycle identity.

The structures provide the right-derived functor and unit isomorphisms.
No particular model comparison isomorphism or unbounded replacement factory
is assumed. All four categories have independent object/morphism universes.

Source: derived here.
-/

@[expose] public noncomputable section

universe uA vA uC vC uD vD uH vH

namespace CategoryTheory.Functor

variable {A : Type uA} [Category.{vA} A]
  {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  {H : Type uH} [Category.{vH} H]
  {W₁ : MorphismProperty A} {W₂ : MorphismProperty C}

private theorem hasRF_of_derivability (Φ : LocalizerMorphism W₁ W₂)
    [Φ.IsRightDerivabilityStructure] (T : C ⥤ H) (h : Φ.Derives T) :
    T.HasRightDerivedFunctor W₂ := by
  letI : T.HasPointwiseRightDerivedFunctor W₂ := h.hasPointwiseRightDerivedFunctor
  exact T.hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor W₂

/-- **Model transport along an actual map.** For \(f:K\to K'\), transport
from the model \(T(\Phi(X))\) to \(T(\Phi(Y))\) is
\(c_v^{-1}\circ R T(L(f))\circ c_u\), where \(u,v\) are the displayed resolutions.

**Hypotheses.** \(\Phi:W_1\to W_2\) is a right-derivability structure, \(L\)
localizes \(W_2\), and \(\Phi\) derives \(T:C\to H\). Both actual resolution
maps belong to \(W_2\); no condition on \(f\) is required.

Source: derived here. -/
def totalRightDerivedResolutionTransport (Φ : LocalizerMorphism W₁ W₂)
    [Φ.IsRightDerivabilityStructure] (T : C ⥤ H) (L : C ⥤ D)
    [L.IsLocalization W₂] (h : Φ.Derives T) (X Y : A)
    {K K' : C} (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (v : K' ⟶ Φ.functor.obj Y) (hv : W₂ v) (f : K ⟶ K') :
    T.obj (Φ.functor.obj X) ⟶ T.obj (Φ.functor.obj Y) := by
  letI : T.HasRightDerivedFunctor W₂ := hasRF_of_derivability Φ T h
  let cu := totalRightDerivedResolutionComparison T L W₂ u hu
  let cv := totalRightDerivedResolutionComparison T L W₂ v hv
  letI : IsIso cv :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h Y v hv
  exact (cu ≫ (T.totalRightDerived L W₂).map (L.map f)) ≫ inv cv

private theorem comparison_comp_map (T : C ⥤ H) (L : C ⥤ D)
    [T.HasRightDerivedFunctor W₂] [L.IsLocalization W₂]
    {K I : C} (u : K ⟶ I) (hu : W₂ u) :
    totalRightDerivedResolutionComparison T L W₂ u hu ≫
        (T.totalRightDerived L W₂).map (L.map u) =
      (T.totalRightDerivedUnit L W₂).app I := by
  letI : IsIso (L.map u) := Localization.inverts L W₂ u hu
  let e := asIso (L.map u)
  change ((T.totalRightDerivedUnit L W₂).app I ≫
    (T.totalRightDerived L W₂).map e.inv) ≫
      (T.totalRightDerived L W₂).map e.hom = (T.totalRightDerivedUnit L W₂).app I
  rw [Category.assoc, ← (T.totalRightDerived L W₂).map_comp, Iso.inv_hom_id,
    (T.totalRightDerived L W₂).map_id, Category.comp_id]

private theorem transport_normalizes (Φ : LocalizerMorphism W₁ W₂)
    [Φ.IsRightDerivabilityStructure] (T : C ⥤ H) (L : C ⥤ D)
    [T.HasRightDerivedFunctor W₂] [L.IsLocalization W₂] (h : Φ.Derives T)
    (X Y : A) {K K' : C} (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (v : K' ⟶ Φ.functor.obj Y) (hv : W₂ v) (f : K ⟶ K') :
    totalRightDerivedResolutionTransport Φ T L h X Y u hu v hv f ≫
        totalRightDerivedResolutionComparison T L W₂ v hv =
      totalRightDerivedResolutionComparison T L W₂ u hu ≫
        (T.totalRightDerived L W₂).map (L.map f) := by
  let cv := totalRightDerivedResolutionComparison T L W₂ v hv
  letI : IsIso cv :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h Y v hv
  let e := asIso cv
  change ((totalRightDerivedResolutionComparison T L W₂ u hu ≫
    (T.totalRightDerived L W₂).map (L.map f)) ≫ e.inv) ≫ e.hom =
      totalRightDerivedResolutionComparison T L W₂ u hu ≫
        (T.totalRightDerived L W₂).map (L.map f)
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem comparison_localized_square (T : C ⥤ H) (L : C ⥤ D)
    [T.HasRightDerivedFunctor W₂] [L.IsLocalization W₂]
    {K K' I I' : C} (u : K ⟶ I) (hu : W₂ u) (v : K' ⟶ I') (hv : W₂ v)
    (f : K ⟶ K') (g : I ⟶ I')
    (hSquare : L.map u ≫ L.map g = L.map f ≫ L.map v) :
    T.map g ≫ totalRightDerivedResolutionComparison T L W₂ v hv =
      totalRightDerivedResolutionComparison T L W₂ u hu ≫
        (T.totalRightDerived L W₂).map (L.map f) := by
  let R := T.totalRightDerived L W₂
  let η := T.totalRightDerivedUnit L W₂
  letI : IsIso (L.map v) := Localization.inverts L W₂ v hv
  letI : IsIso (R.map (L.map v)) := by infer_instance
  apply (cancel_mono (R.map (L.map v))).mp
  calc
    (T.map g ≫ totalRightDerivedResolutionComparison T L W₂ v hv) ≫
        R.map (L.map v) = T.map g ≫ η.app I' := by
      rw [Category.assoc, comparison_comp_map T L v hv]
    _ = η.app I ≫ R.map (L.map g) := by exact η.naturality g
    _ = (totalRightDerivedResolutionComparison T L W₂ u hu ≫ R.map (L.map u)) ≫
        R.map (L.map g) := by rw [comparison_comp_map T L u hu]
    _ = totalRightDerivedResolutionComparison T L W₂ u hu ≫
        R.map (L.map u ≫ L.map g) := by rw [Category.assoc, ← R.map_comp]
    _ = totalRightDerivedResolutionComparison T L W₂ u hu ≫
        R.map (L.map f ≫ L.map v) := by rw [hSquare]
    _ = (totalRightDerivedResolutionComparison T L W₂ u hu ≫ R.map (L.map f)) ≫
        R.map (L.map v) := by rw [R.map_comp, Category.assoc]

/-- **Identity transport.** The identity of \(K\) acts as the identity of
any one actual adapted model over \(K\).

**Hypotheses.** The native right-derivability/localization data are as above,
and \(u:K\to\Phi(X)\) belongs to \(W_2\). No identity-membership hypothesis
for \(W_2\) is needed, since localization preserves identity maps.

Source: derived here. -/
theorem totalRightDerivedResolutionTransport_id (Φ : LocalizerMorphism W₁ W₂)
    [Φ.IsRightDerivabilityStructure] (T : C ⥤ H) (L : C ⥤ D)
    [L.IsLocalization W₂] (h : Φ.Derives T) (X : A)
    {K : C} (u : K ⟶ Φ.functor.obj X) (hu : W₂ u) :
    totalRightDerivedResolutionTransport Φ T L h X X u hu u hu (𝟙 K) =
      𝟙 (T.obj (Φ.functor.obj X)) := by
  letI : T.HasRightDerivedFunctor W₂ := hasRF_of_derivability Φ T h
  let cu := totalRightDerivedResolutionComparison T L W₂ u hu
  letI : IsIso cu :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
  apply (cancel_mono cu).mp
  rw [transport_normalizes Φ T L h X X u hu u hu (𝟙 K),
    L.map_id, (T.totalRightDerived L W₂).map_id, Category.comp_id, Category.id_comp]

/-- **Composition of model maps.** Transport along \(g\circ f\) equals
transport along \(f\) followed by transport along \(g\), for three actual
resolution choices. All three original source objects and maps are retained.

**Hypotheses.** \(\Phi\) is a right-derivability structure deriving \(T\),
\(L\) localizes \(W_2\), and \(u,v,w\) are the displayed maps in \(W_2\).

Source: derived here. -/
theorem totalRightDerivedResolutionTransport_comp (Φ : LocalizerMorphism W₁ W₂)
    [Φ.IsRightDerivabilityStructure] (T : C ⥤ H) (L : C ⥤ D)
    [L.IsLocalization W₂] (h : Φ.Derives T) (X Y Z : A)
    {K K' K'' : C} (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (v : K' ⟶ Φ.functor.obj Y) (hv : W₂ v)
    (w : K'' ⟶ Φ.functor.obj Z) (hw : W₂ w) (f : K ⟶ K') (g : K' ⟶ K'') :
    totalRightDerivedResolutionTransport Φ T L h X Y u hu v hv f ≫
        totalRightDerivedResolutionTransport Φ T L h Y Z v hv w hw g =
      totalRightDerivedResolutionTransport Φ T L h X Z u hu w hw (f ≫ g) := by
  letI : T.HasRightDerivedFunctor W₂ := hasRF_of_derivability Φ T h
  let R := T.totalRightDerived L W₂
  let cw := totalRightDerivedResolutionComparison T L W₂ w hw
  letI : IsIso cw :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h Z w hw
  apply (cancel_mono cw).mp
  calc
    (totalRightDerivedResolutionTransport Φ T L h X Y u hu v hv f ≫
        totalRightDerivedResolutionTransport Φ T L h Y Z v hv w hw g) ≫ cw =
      totalRightDerivedResolutionTransport Φ T L h X Y u hu v hv f ≫
        (totalRightDerivedResolutionComparison T L W₂ v hv ≫ R.map (L.map g)) := by
      rw [Category.assoc, transport_normalizes Φ T L h Y Z v hv w hw g]
    _ = (totalRightDerivedResolutionComparison T L W₂ u hu ≫ R.map (L.map f)) ≫
        R.map (L.map g) := by
      rw [← Category.assoc, transport_normalizes Φ T L h X Y u hu v hv f]
    _ = totalRightDerivedResolutionComparison T L W₂ u hu ≫ R.map (L.map (f ≫ g)) := by
      rw [Category.assoc, ← R.map_comp, ← L.map_comp]
    _ = totalRightDerivedResolutionTransport Φ T L h X Z u hu w hw (f ≫ g) ≫ cw :=
      (transport_normalizes Φ T L h X Z u hu w hw (f ≫ g)).symm

/-- **Identification with an actual localized lift.** If the resolution
square satisfies \(L(g)\circ L(u)=L(v)\circ L(f)\), the model map \(t_f\)
is exactly \(T(g)\). This requires only equality after localization.

**Hypotheses.** The native derivability data derive \(T\), the actual \(u,v\)
belong to \(W_2\), and the displayed square commutes in \(D\).

Source: derived here. -/
theorem totalRightDerivedResolutionTransport_eq_map_of_localized_square
    (Φ : LocalizerMorphism W₁ W₂) [Φ.IsRightDerivabilityStructure]
    (T : C ⥤ H) (L : C ⥤ D) [L.IsLocalization W₂] (h : Φ.Derives T)
    (X Y : A) {K K' : C} (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (v : K' ⟶ Φ.functor.obj Y) (hv : W₂ v) (f : K ⟶ K')
    (g : Φ.functor.obj X ⟶ Φ.functor.obj Y)
    (hSquare : L.map u ≫ L.map g = L.map f ≫ L.map v) :
    totalRightDerivedResolutionTransport Φ T L h X Y u hu v hv f = T.map g := by
  letI : T.HasRightDerivedFunctor W₂ := hasRF_of_derivability Φ T h
  let cv := totalRightDerivedResolutionComparison T L W₂ v hv
  letI : IsIso cv :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h Y v hv
  apply (cancel_mono cv).mp
  rw [transport_normalizes Φ T L h X Y u hu v hv f]
  exact (comparison_localized_square T L u hu v hv f g hSquare).symm

/-- **Independence of localization-equal lifts.** Between two adapted objects,
actual maps \(g,g'\) with \(L(g)=L(g')\) have \(T(g)=T(g')\). This permits
comparison maps represented by different actual lifts to give the same model map.

**Hypotheses.** \(\Phi\) derives \(T\) as a right-derivability structure,
\(L\) localizes \(W_2\), and the two actual maps have equal localized images.

Source: derived here. -/
theorem map_eq_of_localization_eq_on_rightDerived_representatives
    (Φ : LocalizerMorphism W₁ W₂) [Φ.IsRightDerivabilityStructure]
    (T : C ⥤ H) (L : C ⥤ D) [L.IsLocalization W₂] (h : Φ.Derives T)
    (X Y : A) (g g' : Φ.functor.obj X ⟶ Φ.functor.obj Y)
    (hEq : L.map g = L.map g') : T.map g = T.map g' := by
  letI : T.HasRightDerivedFunctor W₂ := hasRF_of_derivability Φ T h
  let η := T.totalRightDerivedUnit L W₂
  letI : IsIso (η.app (Φ.functor.obj Y)) := h.isIso_of_isRightDerivedFunctor η Y
  apply (cancel_mono (η.app (Φ.functor.obj Y))).mp
  rw [η.naturality g, η.naturality g']
  change η.app (Φ.functor.obj X) ≫ (T.totalRightDerived L W₂).map (L.map g) =
    η.app (Φ.functor.obj X) ≫ (T.totalRightDerived L W₂).map (L.map g')
  rw [hEq]

/-- **Canonical isomorphism between two resolution choices.** Two actual
\(W_2\)-maps from the same \(K\) to \(\Phi(X),\Phi(Y)\) give
\(\sigma_{u,v}=c_v^{-1}\circ c_u\). Its two comparison maps are isomorphisms
by native structural derivability, with no chosen-lift outcome as an input.

**Hypotheses.** \(\Phi\) derives \(T\) as a right-derivability structure,
\(L\) localizes \(W_2\), and the displayed \(u,v\) belong to \(W_2\).

Source: derived here. -/
def totalRightDerivedResolutionChoiceIso (Φ : LocalizerMorphism W₁ W₂)
    [Φ.IsRightDerivabilityStructure] (T : C ⥤ H) (L : C ⥤ D)
    [L.IsLocalization W₂] (h : Φ.Derives T) (X Y : A)
    {K : C} (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (v : K ⟶ Φ.functor.obj Y) (hv : W₂ v) :
    T.obj (Φ.functor.obj X) ≅ T.obj (Φ.functor.obj Y) := by
  letI : T.HasRightDerivedFunctor W₂ := hasRF_of_derivability Φ T h
  let cu := totalRightDerivedResolutionComparison T L W₂ u hu
  let cv := totalRightDerivedResolutionComparison T L W₂ v hv
  letI : IsIso cu :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
  letI : IsIso cv :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h Y v hv
  exact asIso cu ≪≫ (asIso cv).symm

private theorem choice_hom_eq_transport_id (Φ : LocalizerMorphism W₁ W₂)
    [Φ.IsRightDerivabilityStructure] (T : C ⥤ H) (L : C ⥤ D)
    [L.IsLocalization W₂] (h : Φ.Derives T) (X Y : A)
    {K : C} (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (v : K ⟶ Φ.functor.obj Y) (hv : W₂ v) :
    (totalRightDerivedResolutionChoiceIso Φ T L h X Y u hu v hv).hom =
      totalRightDerivedResolutionTransport Φ T L h X Y u hu v hv (𝟙 K) := by
  letI : T.HasRightDerivedFunctor W₂ := hasRF_of_derivability Φ T h
  let cu := totalRightDerivedResolutionComparison T L W₂ u hu
  let cv := totalRightDerivedResolutionComparison T L W₂ v hv
  letI : IsIso cu :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h X u hu
  letI : IsIso cv :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ T L h Y v hv
  change cu ≫ inv cv = (cu ≫ (T.totalRightDerived L W₂).map (L.map (𝟙 K))) ≫ inv cv
  rw [L.map_id, (T.totalRightDerived L W₂).map_id, Category.comp_id]

/-- **An actual lift identifies the choice isomorphism.** If
\(L(g)\circ L(u)=L(v)\), then \(\sigma_{u,v}\) has forward map \(T(g)\).
Thus a genuine localized lift identifies the canonical comparison between choices.

**Hypotheses.** The native derivability data derive \(T\); \(u,v\) are actual
maps in \(W_2\) over the same \(K\), and \(g\) is the displayed actual lift.

Source: derived here. -/
theorem totalRightDerivedResolutionChoiceIso_hom_eq_map_of_localized_lift
    (Φ : LocalizerMorphism W₁ W₂) [Φ.IsRightDerivabilityStructure]
    (T : C ⥤ H) (L : C ⥤ D) [L.IsLocalization W₂] (h : Φ.Derives T)
    (X Y : A) {K : C} (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (v : K ⟶ Φ.functor.obj Y) (hv : W₂ v)
    (g : Φ.functor.obj X ⟶ Φ.functor.obj Y)
    (hLift : L.map u ≫ L.map g = L.map v) :
    (totalRightDerivedResolutionChoiceIso Φ T L h X Y u hu v hv).hom = T.map g := by
  rw [choice_hom_eq_transport_id Φ T L h X Y u hu v hv]
  apply totalRightDerivedResolutionTransport_eq_map_of_localized_square
    Φ T L h X Y u hu v hv (𝟙 K) g
  simpa only [L.map_id, Category.id_comp] using hLift

/-- **Identity choice isomorphism.** Comparing one actual resolution with
itself gives the identity of its model object.

**Hypotheses.** The native derivability data derive \(T\), and the actual
map \(u:K\to\Phi(X)\) belongs to \(W_2\).

Source: derived here. -/
theorem totalRightDerivedResolutionChoiceIso_self (Φ : LocalizerMorphism W₁ W₂)
    [Φ.IsRightDerivabilityStructure] (T : C ⥤ H) (L : C ⥤ D)
    [L.IsLocalization W₂] (h : Φ.Derives T) (X : A)
    {K : C} (u : K ⟶ Φ.functor.obj X) (hu : W₂ u) :
    totalRightDerivedResolutionChoiceIso Φ T L h X X u hu u hu =
      Iso.refl (T.obj (Φ.functor.obj X)) := by
  apply Iso.ext
  change (totalRightDerivedResolutionChoiceIso Φ T L h X X u hu u hu).hom = 𝟙 _
  rw [choice_hom_eq_transport_id Φ T L h X X u hu u hu,
    totalRightDerivedResolutionTransport_id Φ T L h X u hu]

/-- **Cocycle for three resolution choices.** For \(u,v,w\) over one \(K\),
\(\sigma_{v,w}\circ\sigma_{u,v}=\sigma_{u,w}\). The canonical model
comparison therefore does not depend on an intermediate resolution choice.

**Hypotheses.** \(\Phi\) derives \(T\), \(L\) localizes \(W_2\), and all
three actual resolution maps belong to \(W_2\). No selected comparison lift
or unbounded replacement factory is assumed.

Source: derived here. -/
theorem totalRightDerivedResolutionChoiceIso_cocycle (Φ : LocalizerMorphism W₁ W₂)
    [Φ.IsRightDerivabilityStructure] (T : C ⥤ H) (L : C ⥤ D)
    [L.IsLocalization W₂] (h : Φ.Derives T) (X Y Z : A)
    {K : C} (u : K ⟶ Φ.functor.obj X) (hu : W₂ u)
    (v : K ⟶ Φ.functor.obj Y) (hv : W₂ v)
    (w : K ⟶ Φ.functor.obj Z) (hw : W₂ w) :
    totalRightDerivedResolutionChoiceIso Φ T L h X Y u hu v hv ≪≫
        totalRightDerivedResolutionChoiceIso Φ T L h Y Z v hv w hw =
      totalRightDerivedResolutionChoiceIso Φ T L h X Z u hu w hw := by
  apply Iso.ext
  change (totalRightDerivedResolutionChoiceIso Φ T L h X Y u hu v hv).hom ≫
      (totalRightDerivedResolutionChoiceIso Φ T L h Y Z v hv w hw).hom =
    (totalRightDerivedResolutionChoiceIso Φ T L h X Z u hu w hw).hom
  rw [choice_hom_eq_transport_id Φ T L h X Y u hu v hv,
    choice_hom_eq_transport_id Φ T L h Y Z v hv w hw,
    choice_hom_eq_transport_id Φ T L h X Z u hu w hw,
    totalRightDerivedResolutionTransport_comp Φ T L h X Y Z u hu v hv w hw (𝟙 K) (𝟙 K),
    Category.id_comp]

end CategoryTheory.Functor
