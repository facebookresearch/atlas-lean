/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.SmallEtaleTorsionCoefficients
public import MathlibExt.AlgebraicGeometry.SmallEtaleKummerFunctoriality
public import MathlibExt.AlgebraicGeometry.ProEtaleCohomologyFunctoriality

/-!
# Functoriality of étale cohomology in the scheme

For a morphism of schemes `g : Y ⟶ X`, base change along `g`
(`SmallEtaleKummerFunctoriality.baseChange`) is a continuous, representably flat functor
`X.Etale ⥤ Y.Etale` between the small étale sites (`baseChange_isContinuous`). It gives the direct
image `SmallEtaleKummerFunctoriality.pushforward g` and an exact inverse image
`pullback g ⊣ pushforward g` on the étale coefficient sheaves
`SmallEtaleTorsionCoefficients.Coefficients`. Inverse image carries the constant sheaf on a module
`M` to the constant sheaf on `M` (`constantSheafPullbackIso`), so étale cohomology, `Ext` from the
constant sheaf `ℤ`, has a pullback map `cohomologyPullback g` for every map of coefficients
`g⁻¹ F ⟶ G`, and `constantCohomologyPullback g` for constant coefficients.

This follows `ProEtaleCohomologyFunctoriality` for the small pro-étale site.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.AlgebraicGeometry.EtaleCohomologyFunctoriality

open CategoryTheory CategoryTheory.Limits Opposite
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open MathlibExt.AlgebraicGeometry.SmallEtaleTorsionCoefficients
open MathlibExt.AlgebraicGeometry.SmallEtaleKummerFunctoriality (baseChange pushforward)
open MathlibExt.AlgebraicGeometry.ProEtaleCohomologyFunctoriality (flatLanExact)

/-- Base change along a morphism of schemes preserves finite limits. -/
instance baseChange_preservesFiniteLimits {Y X : Scheme.{0}} (g : Y ⟶ X) :
    PreservesFiniteLimits (baseChange g) := by
  have : PreservesFiniteLimits (baseChange g ⋙ Etale.forget Y) :=
    inferInstanceAs (PreservesFiniteLimits (Etale.forget X ⋙ Over.pullback g))
  exact ⟨fun _ _ _ ↦ preservesLimitsOfShape_of_reflects_of_preserves
    (baseChange g) (Etale.forget Y)⟩

private instance baseChangeFlat {Y X : Scheme.{0}} (g : Y ⟶ X) :
    RepresentablyFlat (baseChange g) := flat_of_preservesFiniteLimits _

/-- Base change along a morphism of schemes `g : Y ⟶ X`, `U ↦ U ×_X Y`, is continuous for the
small étale topologies. -/
instance baseChange_isContinuous {Y X : Scheme.{0}} (g : Y ⟶ X) :
    (baseChange g).IsContinuous X.smallEtaleTopology Y.smallEtaleTopology := by
  let F : ∀ S : Scheme.{0}, S.Etale ⥤ Over S := fun S ↦
    MorphismProperty.Over.forget (@Etale : MorphismProperty Scheme.{0}) ⊤ S
  let K : ∀ S : Scheme.{0}, GrothendieckTopology (Over S) := fun S ↦
    overGrothendieckTopology (@Etale : MorphismProperty Scheme.{0}) S
  have : (F X).LocallyCoverDense (K X) :=
    instLocallyCoverDenseOverTopMorphismPropertyOverForgetOverGrothendieckTopology _
  have : (F X).IsLocallyFull (K X) := inferInstanceAs ((Etale.forget X).IsLocallyFull _)
  have : (F X).IsLocallyFaithful (K X) := inferInstanceAs ((Etale.forget X).IsLocallyFaithful _)
  rw [Functor.isContinuous_iff_coverPreserving]
  have h : CoverPreserving ((F X).restrictedTopology (K X)) (K Y) (baseChange g ⋙ F Y) := by
    change CoverPreserving _ _ (F X ⋙ Over.pullback g)
    exact CoverPreserving.comp _ _ (Functor.coverPreserving_restrictedTopology _ _)
      (GrothendieckTopology.coverPreserving_overPullback
        (grothendieckTopology (@Etale : MorphismProperty Scheme.{0})) g)
  refine ⟨fun {W R} hR ↦ ?_⟩
  change Sieve.functorPushforward (baseChange g) R ∈ ((F Y).restrictedTopology (K Y)) _
  have : (F Y).LocallyCoverDense (K Y) :=
    instLocallyCoverDenseOverTopMorphismPropertyOverForgetOverGrothendieckTopology _
  have : (F Y).IsLocallyFull (K Y) := inferInstanceAs ((Etale.forget Y).IsLocallyFull _)
  have : (F Y).IsLocallyFaithful (K Y) := inferInstanceAs ((Etale.forget Y).IsLocallyFaithful _)
  rw [Functor.mem_restrictedTopology_iff, ← Sieve.functorPushforward_comp]
  exact h.cover_preserve hR

/-- Inverse image: left Kan extension along base change, followed by sheafification. -/
def pullback {Y X : Scheme.{0}} (g : Y ⟶ X) : Coefficients X ⥤ Coefficients Y :=
  Functor.sheafPullbackConstruction.sheafPullback (baseChange g)
    (ModuleCat.{1} Scalar) X.smallEtaleTopology Y.smallEtaleTopology

/-- Inverse image is left adjoint to direct image. -/
def pullbackAdjunction {Y X : Scheme.{0}} (g : Y ⟶ X) : pullback g ⊣ pushforward g :=
  Functor.sheafPullbackConstruction.sheafAdjunctionContinuous _ _ _ _

instance pullbackAdditive {Y X : Scheme.{0}} (g : Y ⟶ X) : (pullback g).Additive :=
  (pullbackAdjunction g).left_adjoint_additive

instance pullbackFiniteColimits {Y X : Scheme.{0}} (g : Y ⟶ X) :
    PreservesFiniteColimits (pullback g) := by
  let := (pullbackAdjunction g).isLeftAdjoint
  infer_instance

instance pullbackFiniteLimits {Y X : Scheme.{0}} (g : Y ⟶ X) :
    PreservesFiniteLimits (pullback g) := by
  let : ReflectsLimits (forget (ModuleCat.{1} Scalar)) := reflectsLimits_of_reflectsIsomorphisms
  have h : PreservesFiniteLimits
      ((baseChange g).op.lan : (X.Etaleᵒᵖ ⥤ ModuleCat.{1} Scalar) ⥤
        (Y.Etaleᵒᵖ ⥤ ModuleCat.{1} Scalar)) := by
    refine flatLanExact (E := ModuleCat.{1} Scalar) (baseChange g) fun V ↦ ?_
    let : IsFiltered (CostructuredArrow (baseChange g).op V) :=
      IsFiltered.of_equivalence (structuredArrowOpEquivalence (baseChange g) V.unop)
    let : PreservesColimitsOfSize.{0, 1} (forget₂ (ModuleCat.{1} Scalar) AddCommGrpCat.{1}) :=
      ModuleCat.forget₂PreservesColimitsOfSize.{1, 1, 0, 1} Scalar
    let : PreservesFilteredColimitsOfSize.{0, 1} (forget AddCommGrpCat.{1}) :=
      preservesFilteredColimitsOfSize_of_univLE.{1, 1, 0, 1} _
    exact inferInstanceAs (PreservesColimitsOfShape (CostructuredArrow (baseChange g).op V)
      (forget₂ (ModuleCat.{1} Scalar) AddCommGrpCat.{1} ⋙ forget AddCommGrpCat.{1}))
  exact inferInstanceAs (PreservesFiniteLimits
    (Functor.sheafPullbackConstruction.sheafPullback (baseChange g)
      (ModuleCat.{1} Scalar) X.smallEtaleTopology Y.smallEtaleTopology))

/-- **Inverse image of a constant sheaf.** For `g : Y ⟶ X`, the inverse image along `g` of the
constant sheaf on a `Scalar`-module `M` on the small étale site of `X` is the constant sheaf on `M`
on that of `Y`: both functors are left adjoint to global sections (at the terminal object and at
its base change), naturally in `M`. -/
def constantSheafPullbackIso {Y X : Scheme.{0}} (g : Y ⟶ X) :
    constantSheaf X.smallEtaleTopology (ModuleCat.{1} Scalar) ⋙ pullback g ≅
      constantSheaf Y.smallEtaleTopology (ModuleCat.{1} Scalar) :=
  let a := (constantSheafAdj X.smallEtaleTopology (ModuleCat.{1} Scalar)
    (terminalIsTerminal (C := X.Etale))).comp (pullbackAdjunction g)
  let b := constantSheafAdj Y.smallEtaleTopology (ModuleCat.{1} Scalar)
    (IsTerminal.isTerminalObj (baseChange g) _ terminalIsTerminal)
  a.leftAdjointUniq b

/-- The inverse image of the constant sheaf `ℤ` (`constantUnit`) is `constantUnit`. -/
def constantUnitPullbackIso {Y X : Scheme.{0}} (g : Y ⟶ X) :
    (pullback g).obj (constantUnit X) ≅ constantUnit Y :=
  (constantSheafPullbackIso g).app (ModuleCat.of Scalar Scalar)

/-- The inverse of `constantUnitPullbackIso` is the component at `ℤ` of the inverse of
`constantSheafPullbackIso`. -/
theorem constantUnitPullbackIso_inv {Y X : Scheme.{0}} (g : Y ⟶ X) :
    (constantUnitPullbackIso g).inv =
      (constantSheafPullbackIso g).inv.app (ModuleCat.of Scalar Scalar) := by
  rfl

section Isomorphism

-- Base change along `𝟙 X` is the identity: `U ×_X X ≅ U`.
private def baseChangeId (X : Scheme.{0}) : baseChange (𝟙 X) ≅ 𝟭 X.Etale := by
  refine NatIso.ofComponents (fun U ↦ ?_) ?_
  · change (MorphismProperty.Over.pullback (@Etale : MorphismProperty Scheme.{0}) ⊤ (𝟙 X)).obj U ≅ U
    have hp : IsIso (Limits.pullback.fst U.hom (𝟙 X)) :=
      (IsPullback.of_hasPullback U.hom (𝟙 X)).isIso_fst_of_isIso
    refine MorphismProperty.Over.isoMk (asIso (Limits.pullback.fst U.hom (𝟙 X))) ?_
    change Limits.pullback.fst U.hom (𝟙 X) ≫ U.hom = Limits.pullback.snd U.hom (𝟙 X)
    simpa only [Category.comp_id] using Limits.pullback.condition (f := U.hom) (g := 𝟙 X)
  · intro U V f
    apply MorphismProperty.Over.Hom.ext
    change Limits.pullback.lift (Limits.pullback.fst U.hom (𝟙 X) ≫ f.left)
        (Limits.pullback.snd U.hom (𝟙 X)) (by simp [Limits.pullback.condition]) ≫
        Limits.pullback.fst V.hom (𝟙 X) = Limits.pullback.fst U.hom (𝟙 X) ≫ f.left
    exact Limits.pullback.lift_fst _ _ _

-- For `α : Y ≅ X`, base change along `α.inv` and `α.hom` are inverse equivalences of small étale
-- sites.
private def baseChangeEquivalence {Y X : Scheme.{0}} (α : Y ≅ X) : Y.Etale ≌ X.Etale :=
  CategoryTheory.Equivalence.mk (baseChange α.inv) (baseChange α.hom)
    ((baseChangeId Y).symm ≪≫ MorphismProperty.Over.pullbackCongr α.hom_inv_id.symm ≪≫
      MorphismProperty.Over.pullbackComp α.hom α.inv)
    ((MorphismProperty.Over.pullbackComp α.inv α.hom).symm ≪≫
      MorphismProperty.Over.pullbackCongr α.inv_hom_id ≪≫ baseChangeId X)

/-- For an isomorphism of schemes `α : Y ≅ X`, base change along `α⁻¹` is left adjoint to base
change along `α`: the two are inverse equivalences of the small étale sites, with unit and counit
built from `U ×_X X ≅ U` and base change along composites. -/
def baseChangeAdjunction {Y X : Scheme.{0}} (α : Y ≅ X) :
    baseChange α.inv ⊣ baseChange α.hom :=
  (baseChangeEquivalence α).toAdjunction

/-- **Inverse image along an isomorphism is direct image along its inverse.** For an isomorphism
of schemes `α : Y ≅ X`, the inverse image `α⁻¹` from étale sheaves on `X` to étale sheaves on `Y`
is the direct image along `α⁻¹ : X ⟶ Y`: both are left adjoint to the direct image along `α`, as
base change along `α` and along its inverse are inverse equivalences of the small étale sites. -/
def pullbackIsoPushforwardInv {Y X : Scheme.{0}} (α : Y ≅ X) :
    pullback α.hom ≅ pushforward α.inv :=
  (pullbackAdjunction α.hom).leftAdjointUniq
    ((baseChangeAdjunction α).sheafPushforwardContinuous
      (E := ModuleCat.{1} Scalar) Y.smallEtaleTopology X.smallEtaleTopology)

/-- **The comparison `M_Y ≅ α⁻¹ M_X ≅ (α⁻¹)_* M_X`, on adjuncts.** For an isomorphism of schemes
`α : Y ≅ X` and a `Scalar`-module `N`, the map from the constant sheaf `N` on `Y` to the direct
image along `α⁻¹` of the constant sheaf `N` on `X`, given by `constantSheafPullbackIso` and
`pullbackIsoPushforwardInv`, has as adjunct at the base change of the terminal object the
restriction along the counit of `baseChangeAdjunction` of the constant section at the terminal
object. -/
theorem homEquiv_constantSheafPullbackIso_inv {Y X : Scheme.{0}} (α : Y ≅ X)
    (N : ModuleCat.{1} Scalar) :
    (constantSheafAdj Y.smallEtaleTopology (ModuleCat.{1} Scalar)
      (IsTerminal.isTerminalObj (baseChange α.hom) _ terminalIsTerminal)).homEquiv _ _
      ((constantSheafPullbackIso α.hom).inv.app N ≫
        (pullbackIsoPushforwardInv α).hom.app
          ((constantSheaf X.smallEtaleTopology (ModuleCat.{1} Scalar)).obj N)) =
      (toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj N)).app (op (⊤_ X.Etale)) ≫
        ((presheafToSheaf X.smallEtaleTopology _).obj ((Functor.const X.Etaleᵒᵖ).obj N)).obj.map
          ((baseChangeAdjunction α).counit.app (⊤_ X.Etale)).op := by
  let a := (constantSheafAdj X.smallEtaleTopology (ModuleCat.{1} Scalar)
    (terminalIsTerminal (C := X.Etale))).comp (pullbackAdjunction α.hom)
  let b := constantSheafAdj Y.smallEtaleTopology (ModuleCat.{1} Scalar)
    (IsTerminal.isTerminalObj (baseChange α.hom) _ terminalIsTerminal)
  let adj' := (baseChangeAdjunction α).sheafPushforwardContinuous
    (E := ModuleCat.{1} Scalar) Y.smallEtaleTopology X.smallEtaleTopology
  let T' := (baseChange α.hom).obj (⊤_ X.Etale)
  have e1 : (constantSheafPullbackIso α.hom).inv.app N = (b.leftAdjointUniq a).hom.app N :=
    Adjunction.leftAdjointUniq_inv_app a b N
  have e2 := Adjunction.unit_leftAdjointUniq_hom_app b a N
  have e3 : (pullbackAdjunction α.hom).unit.app ((constantSheaf X.smallEtaleTopology _).obj N) ≫
      (pushforward α.hom).map ((pullbackIsoPushforwardInv α).hom.app
        ((constantSheaf X.smallEtaleTopology _).obj N)) =
        adj'.unit.app ((constantSheaf X.smallEtaleTopology _).obj N) :=
    Adjunction.unit_leftAdjointUniq_hom_app (pullbackAdjunction α.hom) adj' _
  have e5 : ((sheafSections Y.smallEtaleTopology (ModuleCat.{1} Scalar)).obj (op T')).map
      ((pullbackIsoPushforwardInv α).hom.app ((constantSheaf X.smallEtaleTopology _).obj N)) =
      ((sheafSections X.smallEtaleTopology (ModuleCat.{1} Scalar)).obj (op (⊤_ X.Etale))).map
        ((pushforward α.hom).map ((pullbackIsoPushforwardInv α).hom.app
          ((constantSheaf X.smallEtaleTopology _).obj N))) :=
    rfl
  rw [Adjunction.homEquiv_naturality_right, e1, Adjunction.homEquiv_unit, e2]
  simp only [a, Adjunction.comp_unit_app, constantSheafAdj, constantPresheafAdj_unit_app,
    Category.id_comp, Category.assoc]
  erw [e5, ← Functor.map_comp, e3]
  simp only [evaluation_obj_map, sheafificationAdjunction_unit_app]
  congr 1

end Isomorphism

variable {Y X : Scheme.{0}} [HasExt.{2} (Coefficients X)] [HasExt.{2} (Coefficients Y)]

/-- **Pullback on étale cohomology.** For `g : Y ⟶ X` and a map of coefficient sheaves
`c : g⁻¹ F ⟶ G`, the map `Ext^n(ℤ, F) → Ext^n(ℤ, G)` from the étale cohomology of `F` on `X` to
that of `G` on `Y` (main's cohomology: `Ext` from the constant sheaf `constantUnit`), induced by the
exact inverse image `g⁻¹`, then `c`, and the identification `g⁻¹ ℤ ≅ ℤ`. -/
def cohomologyPullback (g : Y ⟶ X) {F : Coefficients X} {G : Coefficients Y}
    (c : (pullback g).obj F ⟶ G) (n : ℕ) :
    Abelian.Ext.{2} (constantUnit X) F n →+ Abelian.Ext.{2} (constantUnit Y) G n :=
  ((Abelian.Ext.mk₀ (constantUnitPullbackIso g).inv).precomp G (zero_add n)).comp
    (((Abelian.Ext.mk₀ c).postcomp _ (add_zero n)).comp ((pullback g).mapExtAddHom _ _ n))

/-- **Pullback on étale cohomology with constant coefficients.** For `g : Y ⟶ X` and a
`Scalar`-module `M`, the map from the étale cohomology of `X` with coefficients in the constant
sheaf `M` to that of `Y`, through `g⁻¹ M ≅ M` (`constantSheafPullbackIso`). -/
def constantCohomologyPullback (g : Y ⟶ X) (M : ModuleCat.{1} Scalar) (n : ℕ) :
    Abelian.Ext.{2} (constantUnit X)
        ((constantSheaf X.smallEtaleTopology (ModuleCat.{1} Scalar)).obj M) n →+
      Abelian.Ext.{2} (constantUnit Y)
        ((constantSheaf Y.smallEtaleTopology (ModuleCat.{1} Scalar)).obj M) n :=
  cohomologyPullback g ((constantSheafPullbackIso g).hom.app M) n

/-- `cohomologyPullback g c n` sends a class `x` to `ℤ_Y ≅ g⁻¹ ℤ_X`, then `g⁻¹ x`, then `c`. -/
theorem cohomologyPullback_apply (g : Y ⟶ X) {F : Coefficients X} {G : Coefficients Y}
    (c : (pullback g).obj F ⟶ G) (n : ℕ) (x : Abelian.Ext.{2} (constantUnit X) F n) :
    cohomologyPullback g c n x =
      (Abelian.Ext.mk₀ (constantUnitPullbackIso g).inv).comp
        ((Abelian.Ext.mapExactFunctor (pullback g) x).comp (Abelian.Ext.mk₀ c) (add_zero n))
        (zero_add n) := by
  rfl

/-- `constantCohomologyPullback g M n` is `cohomologyPullback g` along `g⁻¹ M ≅ M`. -/
theorem constantCohomologyPullback_eq (g : Y ⟶ X) (M : ModuleCat.{1} Scalar) (n : ℕ) :
    constantCohomologyPullback g M n =
      cohomologyPullback g ((constantSheafPullbackIso g).hom.app M) n := by
  rfl

/-- Composing a class with a map of coefficients `f : F' ⟶ F` before the pullback is pulling back
along `g⁻¹ f ≫ c`. -/
theorem cohomologyPullback_comp_mk₀ (g : Y ⟶ X) {F F' : Coefficients X} {G : Coefficients Y}
    (f : F' ⟶ F) (c : (pullback g).obj F ⟶ G) {n : ℕ}
    (x : Abelian.Ext.{2} (constantUnit X) F' n) :
    cohomologyPullback g c n (x.comp (Abelian.Ext.mk₀ f) (add_zero n)) =
      cohomologyPullback g ((pullback g).map f ≫ c) n x := by
  change (Abelian.Ext.mk₀ (constantUnitPullbackIso g).inv).comp
      ((Abelian.Ext.mapExactFunctor (pullback g) (x.comp (Abelian.Ext.mk₀ f) (add_zero n))).comp
        (Abelian.Ext.mk₀ c) (add_zero n)) (zero_add n) =
    (Abelian.Ext.mk₀ (constantUnitPullbackIso g).inv).comp
      ((Abelian.Ext.mapExactFunctor (pullback g) x).comp
        (Abelian.Ext.mk₀ ((pullback g).map f ≫ c)) (add_zero n)) (zero_add n)
  rw [Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀,
    Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀]

/-- Pulling back along `c ≫ d` is pulling back along `c`, then composing with `d`. -/
theorem cohomologyPullback_comp (g : Y ⟶ X) {F : Coefficients X} {G G' : Coefficients Y}
    (c : (pullback g).obj F ⟶ G) (d : G ⟶ G') {n : ℕ} (x : Abelian.Ext.{2} (constantUnit X) F n) :
    cohomologyPullback g (c ≫ d) n x =
      (cohomologyPullback g c n x).comp (Abelian.Ext.mk₀ d) (add_zero n) := by
  change (Abelian.Ext.mk₀ (constantUnitPullbackIso g).inv).comp
      ((Abelian.Ext.mapExactFunctor (pullback g) x).comp
        (Abelian.Ext.mk₀ (c ≫ d)) (add_zero n)) (zero_add n) =
    ((Abelian.Ext.mk₀ (constantUnitPullbackIso g).inv).comp
      ((Abelian.Ext.mapExactFunctor (pullback g) x).comp
        (Abelian.Ext.mk₀ c) (add_zero n)) (zero_add n)).comp (Abelian.Ext.mk₀ d) (add_zero n)
  rw [← Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.comp_assoc_of_third_deg_zero,
    Abelian.Ext.comp_assoc_of_third_deg_zero]

end MathlibExt.AlgebraicGeometry.EtaleCohomologyFunctoriality
