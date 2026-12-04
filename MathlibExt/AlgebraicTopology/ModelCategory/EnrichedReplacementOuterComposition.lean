/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedReplacementMiddleComposition

/-!
# Outside and middle changes in chosen derived composition

The qualified bifibrant Hom coordinates identify how the chosen composition acts under
changes of its outside objects. Apply this naturality along the actual weak replacement
counit of the outside source and the actual weak replacement unit of the outside target.
The middle-generator law lets the same comparison pass through the actual weak span
`Y ← QY → R(QY)`, so it holds for arbitrary middle objects as well.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe uV vV uC vC

open CategoryTheory CategoryTheory.Functor MonoidalCategory Opposite

namespace HomotopicalAlgebra.EnrichedReplacementChoiceNaturality

open ChosenDerivedEnrichedComposition ChosenEnrichedHomLocalization EnrichedReplacementChoiceIso
open CategoryTheory.Enriched.ProjectedComposition

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [ModelCategory V]
  {C : Type uC} [Category.{vC} C] [ModelCategory C] [EnrichedOrdinaryCategory V C]
  [MonoidalCategory (weakEquivalences V).Localization] [(weakEquivalences V).Q.LaxMonoidal]

local notation "HC" => MorphismProperty.Localization (weakEquivalences C)
local notation "HV" => MorphismProperty.Localization (weakEquivalences V)
local notation "γC" => MorphismProperty.Q (weakEquivalences C)
local notation "γV" => MorphismProperty.Q (weakEquivalences V)
local notation "restrict" => Functor.obj (Functor.obj (whiskeringLeft₂ HV) (Functor.op γC)) γC

variable (q : CofibrantReplacementData (C := C)) (r : FibrantReplacementData (C := C))
  (h : HomClassCompatibility (V := V) (C := C))

private abbrev B := BifibrantEnrichedHomComparison.bifibrant q r

private abbrev src {X₀ X : C} (f : X₀ ⟶ X) (Y : C) :=
  ((derived q r h).map ((γC).map f).op).app ((γC).obj Y)

private abbrev tgt (X : C) {Z Z₁ : C} (g : Z ⟶ Z₁) :=
  ((derived q r h).obj (op ((γC).obj X))).map ((γC).map g)

private abbrev compose (X Y Z : C) :=
  @eComp HV _ _ HC (enrichment q r h) ((γC).obj X) ((γC).obj Y) ((γC).obj Z)

private def baseIso : (restrict).obj (derived q r h) ≅ BifibrantEnrichedHomComparison.raw q r :=
  (restrict).mapIso (BifibrantEnrichedHomComparison.derivedIso q r h).symm ≪≫
    Localization.Lifting₂.iso (γC).op γC (weakEquivalences C).op (weakEquivalences C)
      (BifibrantEnrichedHomComparison.raw q r) (BifibrantEnrichedHomComparison.derived q r h)

private abbrev chart (X Y : C) :
    ((derived q r h).obj (op ((γC).obj X))).obj ((γC).obj Y) ≅
      (γV).obj ((B q r).obj X ⟶[V] (B q r).obj Y) := ((baseIso q r h).app (op X)).app Y

omit [MonoidalCategory (weakEquivalences V).Localization] [(weakEquivalences V).Q.LaxMonoidal] in
private theorem chart_eq (X Y : C) :
    homIso q r h ((γC).obj X) ((γC).obj Y) = chart q r h X Y := by
  unfold homIso
  let e := ((BifibrantEnrichedHomComparison.derivedIso q r h).symm.app
    (op ((γC).obj X))).app ((γC).obj Y)
  let liftCoord := ((Localization.Lifting₂.iso (γC).op γC
    (weakEquivalences C).op (weakEquivalences C)
    (BifibrantEnrichedHomComparison.raw q r) (BifibrantEnrichedHomComparison.derived q r h)).app
      (op X)).app Y
  change e ≪≫ Iso.refl _ ≪≫ liftCoord = e ≪≫ liftCoord
  rw [Iso.refl_trans]

omit [MonoidalCategory (weakEquivalences V).Localization] [(weakEquivalences V).Q.LaxMonoidal] in
private theorem source_chart {X₀ X : C} (f : X₀ ⟶ X) (Y : C) :
    src q r h f Y ≫ (chart q r h X₀ Y).hom =
      (chart q r h X Y).hom ≫ pre γV ((B q r).map f) ((B q r).obj Y) :=
  congrArg (fun t => t.app Y) ((baseIso q r h).hom.naturality f.op)

omit [MonoidalCategory (weakEquivalences V).Localization] [(weakEquivalences V).Q.LaxMonoidal] in
private theorem target_chart (X : C) {Z Z₁ : C} (g : Z ⟶ Z₁) :
    tgt q r h X g ≫ (chart q r h X Z₁).hom =
      (chart q r h X Z).hom ≫ post γV ((B q r).obj X) ((B q r).map g) :=
  ((baseIso q r h).hom.app (op X)).naturality g

private theorem compose_chart (X Y Z : C) :
    compose q r h X Y Z ≫ (chart q r h X Z).hom =
      ((chart q r h X Y).hom ⊗ₘ (chart q r h Y Z).hom) ≫
        comp γV ((B q r).obj X) ((B q r).obj Y) ((B q r).obj Z) := by
  have formula := composition_formula q r h ((γC).obj X) ((γC).obj Y) ((γC).obj Z)
  rw [chart_eq q r h X Y, chart_eq q r h Y Z, chart_eq q r h X Z] at formula
  change compose q r h X Y Z = ((chart q r h X Y).hom ⊗ₘ (chart q r h Y Z).hom) ≫
    Functor.LaxMonoidal.μ γV _ _ ≫
      (γV).map (eComp V ((B q r).obj X) ((B q r).obj Y) ((B q r).obj Z)) ≫
      (chart q r h X Z).inv at formula
  rw [formula]
  simp only [Enriched.ProjectedComposition.comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem compose_outer {X₀ X Y Z Z₁ : C} (f : X₀ ⟶ X) (g : Z ⟶ Z₁) :
    compose q r h X Y Z ≫ src q r h f Z ≫ tgt q r h X₀ g =
      (src q r h f Y ⊗ₘ tgt q r h Y g) ≫ compose q r h X₀ Y Z₁ := by
  let c := compose q r h
  let n (U T : C) := (chart q r h U T).hom
  let first := src q r h f
  let last (U : C) := tgt q r h U g
  let B := B q r
  let F := B.map f
  let G := B.map g
  apply (cancel_mono (n X₀ Z₁)).mp
  calc
    _ = c X Y Z ≫ first Z ≫ last X₀ ≫ n X₀ Z₁ :=
      (Category.assoc _ _ _).trans (congrArg (c X Y Z ≫ ·) (Category.assoc _ _ _))
    _ = c X Y Z ≫ first Z ≫ n X₀ Z ≫ post γV (B.obj X₀) G := by
      rw [target_chart]
    _ = c X Y Z ≫ n X Z ≫ pre γV F (B.obj Z) ≫ post γV (B.obj X₀) G := by
      have eq : first Z ≫ n X₀ Z = n X Z ≫ pre γV F (B.obj Z) := source_chart q r h f Z
      rw [← Category.assoc (first Z), eq, Category.assoc (n X Z)]
    _ = (n X Y ⊗ₘ n Y Z) ≫ comp γV (B.obj X) (B.obj Y) (B.obj Z) ≫
        pre γV F (B.obj Z) ≫ post γV (B.obj X₀) G := by
      have eq : c X Y Z ≫ n X Z =
          (n X Y ⊗ₘ n Y Z) ≫ comp γV (B.obj X) (B.obj Y) (B.obj Z) :=
        compose_chart q r h X Y Z
      rw [← Category.assoc (c X Y Z), eq, Category.assoc (n X Y ⊗ₘ n Y Z)]
    _ = ((n X Y ≫ pre γV F (B.obj Y)) ⊗ₘ (n Y Z ≫ post γV (B.obj Y) G)) ≫
        comp γV (B.obj X₀) (B.obj Y) (B.obj Z₁) := outer_inputs F G (n X Y) (n Y Z)
    _ = ((first Y ≫ n X₀ Y) ⊗ₘ (last Y ≫ n Y Z₁)) ≫
        comp γV (B.obj X₀) (B.obj Y) (B.obj Z₁) := by rw [source_chart, target_chart]
    _ = (first Y ⊗ₘ last Y) ≫ c X₀ Y Z₁ ≫ n X₀ Z₁ := by
      rw [← tensorHom_comp_tensorHom_assoc, compose_chart]
    _ = _ := (Category.assoc _ _ _).symm

private theorem compose_target_original (X Y : HC) {Z Z' : C} (g : Z ⟶ Z') :
    @eComp HV _ _ HC (enrichment q r h) X Y ((γC).obj Z) ≫
        ((derived q r h).obj (op X)).map ((γC).map g) =
      (((derived q r h).obj (op X)).obj Y ◁ ((derived q r h).obj (op Y)).map ((γC).map g)) ≫
        @eComp HV _ _ HC (enrichment q r h) X Y ((γC).obj Z') := by
  let objects := Localization.Construction.objEquiv (weakEquivalences C)
  obtain ⟨X, rfl⟩ := objects.surjective X
  obtain ⟨Y, rfl⟩ := objects.surjective Y
  have identity (T : C) : src q r h (𝟙 X) T = 𝟙 _ := by
    dsimp only [src]
    rw [(γC).map_id]
    change ((derived q r h).map (𝟙 (op ((γC).obj X)))).app ((γC).obj T) = _
    rw [(derived q r h).map_id, NatTrans.id_app]
  have result := compose_outer q r h (Y := Y) (𝟙 X) g
  rw [identity Z, identity Y] at result
  have cleaned := (congrArg (compose q r h X Y Z ≫ ·)
    (Category.id_comp (tgt q r h X g))).symm.trans result
  rw [id_tensorHom] at cleaned
  exact cleaned

/-- Chosen composition is natural in the target along every ordinary localized arrow.
The natural transformation is descended from its checked original-generator equation. -/
theorem chosenComposition_target (X Y : HC) {Z Z' : HC} (g : Z ⟶ Z') :
    @eComp HV _ _ HC (enrichment q r h) X Y Z ≫ ((derived q r h).obj (op X)).map g =
      (((derived q r h).obj (op X)).obj Y ◁ ((derived q r h).obj (op Y)).map g) ≫
        @eComp HV _ _ HC (enrichment q r h) X Y Z' := by
  let F := (derived q r h).obj (op Y) ⋙ tensorLeft (((derived q r h).obj (op X)).obj Y)
  let G := (derived q r h).obj (op X)
  let component (T : HC) := @eComp HV _ _ HC (enrichment q r h) X Y T
  let raw : (γC ⋙ F) ⟶ (γC ⋙ G) :=
    { app := fun T => component ((γC).obj T)
      naturality := fun _ _ f => (compose_target_original q r h X Y f).symm }
  let : Localization.Lifting γC (weakEquivalences C) (γC ⋙ F) F := ⟨Iso.refl _⟩
  let : Localization.Lifting γC (weakEquivalences C) (γC ⋙ G) G := ⟨Iso.refl _⟩
  let chosen := Localization.liftNatTrans γC (weakEquivalences C) (γC ⋙ F) (γC ⋙ G) F G raw
  have read (T : HC) : chosen.app T = component T := by
    obtain ⟨T, rfl⟩ := (Localization.Construction.objEquiv (weakEquivalences C)).surjective T
    have eq := Localization.liftNatTrans_app γC (weakEquivalences C) (γC ⋙ F) (γC ⋙ G) F G raw T
    change chosen.app ((γC).obj T) = 𝟙 _ ≫ component ((γC).obj T) ≫ 𝟙 _ at eq
    rw [Category.id_comp, Category.comp_id] at eq
    exact eq
  have eq := (chosen.naturality g).symm
  rw [read Z, read Z'] at eq
  exact eq

/-- Sliding the actual middle generator across the chosen composition. The middle arrow is
arbitrary; invertibility is needed only when using this equation to transport an equality. -/
theorem chosenComposition_middle (X Z : C) {Y Y' : C} (f : Y ⟶ Y') :
    (((derived q r h).obj (op ((γC).obj X))).map ((γC).map f) ⊗ₘ
      𝟙 (((derived q r h).obj (op ((γC).obj Y'))).obj ((γC).obj Z))) ≫
      @eComp HV _ _ HC (enrichment q r h) ((γC).obj X) ((γC).obj Y') ((γC).obj Z) =
    (𝟙 (((derived q r h).obj (op ((γC).obj X))).obj ((γC).obj Y)) ⊗ₘ
      ((derived q r h).map ((γC).map f).op).app ((γC).obj Z)) ≫
      @eComp HV _ _ HC (enrichment q r h) ((γC).obj X) ((γC).obj Y) ((γC).obj Z) := by
  let c := compose q r h
  let n (U T : C) := (chart q r h U T).hom
  let t := tgt q r h X f
  let s := src q r h f Z
  let B := B q r
  let F := B.map f
  let projected (U : C) := comp γV (B.obj X) (B.obj U) (B.obj Z)
  let left := t ⊗ₘ 𝟙 (((derived q r h).obj (op ((γC).obj Y'))).obj ((γC).obj Z))
  let right := 𝟙 (((derived q r h).obj (op ((γC).obj X))).obj ((γC).obj Y)) ⊗ₘ s
  change left ≫ c X Y' Z = right ≫ c X Y Z
  apply (cancel_mono (n X Z)).mp
  calc
    _ = left ≫ (n X Y' ⊗ₘ n Y' Z) ≫ projected Y' :=
      (Category.assoc _ _ _).trans (congrArg (left ≫ ·) (compose_chart q r h X Y' Z))
    _ = ((t ≫ n X Y') ⊗ₘ n Y' Z) ≫ projected Y' := by
      dsimp only [left]
      rw [tensorHom_comp_tensorHom_assoc, Category.id_comp]
    _ = ((n X Y ≫ post γV (B.obj X) F) ⊗ₘ n Y' Z) ≫ projected Y' :=
      congrArg (fun k => (k ⊗ₘ n Y' Z) ≫ projected Y') (target_chart q r h X f)
    _ = (n X Y ⊗ₘ (n Y' Z ≫ pre γV F (B.obj Z))) ≫ projected Y :=
      middle_inputs F (n X Y) (n Y' Z)
    _ = (n X Y ⊗ₘ (s ≫ n Y Z)) ≫ projected Y :=
      congrArg (fun k => (n X Y ⊗ₘ k) ≫ projected Y) (source_chart q r h f Z).symm
    _ = right ≫ (n X Y ⊗ₘ n Y Z) ≫ projected Y := by
      dsimp only [right]
      rw [tensorHom_comp_tensorHom_assoc, Category.id_comp]
    _ = _ := (congrArg (right ≫ ·) (compose_chart q r h X Y Z).symm).trans
      (Category.assoc _ _ _).symm

variable (q₂ : CofibrantReplacementData (C := C)) (r₂ : FibrantReplacementData (C := C))

/-- The actual replacement-choice natural isomorphism preserves composition through an original
bifibrant middle object, with no restrictions on either outside object. -/
theorem derivedChoiceIso_map_comp_bifibrant_middle (X Y Z : C) [IsCofibrant Y] [IsFibrant Y] :
    @eComp HV _ _ HC (enrichment q r h) ((γC).obj X) ((γC).obj Y) ((γC).obj Z) ≫
        ((derivedChoiceIso q q₂ r r₂ h).hom.app (op ((γC).obj X))).app ((γC).obj Z) =
      (((derivedChoiceIso q q₂ r r₂ h).hom.app (op ((γC).obj X))).app ((γC).obj Y) ⊗ₘ
        ((derivedChoiceIso q q₂ r r₂ h).hom.app (op ((γC).obj Y))).app ((γC).obj Z)) ≫
      @eComp HV _ _ HC (enrichment q₂ r₂ h) ((γC).obj X) ((γC).obj Y) ((γC).obj Z) := by
  let X₀ := q.Q.obj X
  let Z₁ := r.R.obj Z
  let f : X₀ ⟶ X := q.q.app X
  let g : Z ⟶ Z₁ := r.r.app Z
  let c₁ := compose q r h
  let c₂ := compose q₂ r₂ h
  let θ := (derivedChoiceIso q q₂ r r₂ h).hom
  let cmp (U T : C) := (θ.app (op ((γC).obj U))).app ((γC).obj T)
  let s₁ := src q r h f
  let s₂ := src q₂ r₂ h f
  let t₁ (U : C) := tgt q r h U g
  let t₂ (U : C) := tgt q₂ r₂ h U g
  let : IsIso ((γC).map f) :=
    Localization.inverts γC (weakEquivalences C) f (q.q_trivialFibration X).2
  let : IsIso ((γC).map g) :=
    Localization.inverts γC (weakEquivalences C) g (r.r_trivialCofibration Z).2
  let : IsIso (s₂ Z) := by dsimp only [s₂, src]; infer_instance
  let : IsIso (t₂ X₀) := by dsimp only [t₂, tgt]; infer_instance
  let : IsCofibrant X₀ := q.q_cofibrant X
  let : IsFibrant Z₁ := r.r_fibrant Z
  have source_square : s₁ Y ≫ cmp X₀ Y = cmp X Y ≫ s₂ Y :=
    congrArg (fun k => k.app ((γC).obj Y)) (θ.naturality ((γC).map f).op)
  have target_square : t₁ Y ≫ cmp Y Z₁ = cmp Y Z ≫ t₂ Y :=
    (θ.app (op ((γC).obj Y))).naturality ((γC).map g)
  let arrow : ((op ((γC).obj X), (γC).obj Z) : HCᵒᵖ × HC) ⟶
      (op ((γC).obj X₀), (γC).obj Z₁) := (((γC).map f).op, (γC).map g)
  have outside : (s₁ Z ≫ t₁ X₀) ≫ cmp X₀ Z₁ = cmp X Z ≫ s₂ Z ≫ t₂ X₀ :=
    (uncurry.map θ).naturality arrow
  have replaced : c₁ X₀ Y Z₁ ≫ cmp X₀ Z₁ = (cmp X₀ Y ⊗ₘ cmp Y Z₁) ≫ c₂ X₀ Y Z₁ :=
    derivedChoiceIso_map_comp_at_bifibrant_middle q r h q₂ r₂ X₀ Y Z₁
  change c₁ X Y Z ≫ cmp X Z = (cmp X Y ⊗ₘ cmp Y Z) ≫ c₂ X Y Z
  apply (cancel_mono (s₂ Z ≫ t₂ X₀)).mp
  calc
    _ = c₁ X Y Z ≫ (s₁ Z ≫ t₁ X₀) ≫ cmp X₀ Z₁ := by
      rw [Category.assoc, ← outside]
    _ = (s₁ Y ⊗ₘ t₁ Y) ≫ c₁ X₀ Y Z₁ ≫ cmp X₀ Z₁ := by
      rw [← Category.assoc, compose_outer, Category.assoc]
    _ = (s₁ Y ⊗ₘ t₁ Y) ≫ (cmp X₀ Y ⊗ₘ cmp Y Z₁) ≫ c₂ X₀ Y Z₁ := by rw [replaced]
    _ = (cmp X Y ⊗ₘ cmp Y Z) ≫ (s₂ Y ⊗ₘ t₂ Y) ≫ c₂ X₀ Y Z₁ := by
      rw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
        source_square, target_square]
    _ = (cmp X Y ⊗ₘ cmp Y Z) ≫ c₂ X Y Z ≫ (s₂ Z ≫ t₂ X₀) := by
      rw [← compose_outer]
    _ = _ := (Category.assoc _ _ _).symm

private abbrev cmpHom (X Z : C) :=
  ((derivedChoiceIso q q₂ r r₂ h).hom.app (op ((γC).obj X))).app ((γC).obj Z)

private abbrev choiceLeft (X Y Z : C) := compose q r h X Y Z ≫ cmpHom q r h q₂ r₂ X Z

private abbrev choiceRight (X Y Z : C) :=
  (cmpHom q r h q₂ r₂ X Y ⊗ₘ cmpHom q r h q₂ r₂ Y Z) ≫ compose q₂ r₂ h X Y Z

-- A weak middle arrow tests both comparisons on the same mixed pair of Hom objects.
private theorem comp_iff_of_weak_middle (X Z : C) {Y Y' : C} (f : Y ⟶ Y')
    (hf : weakEquivalences C f) :
    (choiceLeft q r h q₂ r₂ X Y Z = choiceRight q r h q₂ r₂ X Y Z) ↔
      (choiceLeft q r h q₂ r₂ X Y' Z = choiceRight q r h q₂ r₂ X Y' Z) := by
  let θ := (derivedChoiceIso q q₂ r r₂ h).hom
  let cmp := cmpHom q r h q₂ r₂
  let left (U : C) := choiceLeft q r h q₂ r₂ X U Z
  let right (U : C) := choiceRight q r h q₂ r₂ X U Z
  let c₂ := compose q₂ r₂ h
  let t₁ := tgt q r h X f
  let s₁ := src q r h f Z
  let t₂ := tgt q₂ r₂ h X f
  let s₂ := src q₂ r₂ h f Z
  let switchLeft := t₁ ⊗ₘ 𝟙 (((derived q r h).obj (op ((γC).obj Y'))).obj ((γC).obj Z))
  let switchRight := 𝟙 (((derived q r h).obj (op ((γC).obj X))).obj ((γC).obj Y)) ⊗ₘ s₁
  let switchLeft₂ := t₂ ⊗ₘ 𝟙 (((derived q₂ r₂ h).obj (op ((γC).obj Y'))).obj ((γC).obj Z))
  let switchRight₂ := 𝟙 (((derived q₂ r₂ h).obj (op ((γC).obj X))).obj ((γC).obj Y)) ⊗ₘ s₂
  have middle₁ : switchLeft ≫ compose q r h X Y' Z = switchRight ≫ compose q r h X Y Z :=
    chosenComposition_middle q r h X Z f
  have middle₂ : switchLeft₂ ≫ c₂ X Y' Z = switchRight₂ ≫ c₂ X Y Z :=
    chosenComposition_middle q₂ r₂ h X Z f
  have balanceLeft : switchLeft ≫ left Y' = switchRight ≫ left Y :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ cmp X Z) middle₁).trans
      (Category.assoc _ _ _))
  have target_square : t₁ ≫ cmp X Y' = cmp X Y ≫ t₂ :=
    (θ.app (op ((γC).obj X))).naturality ((γC).map f)
  have source_square : s₁ ≫ cmp Y Z = cmp Y' Z ≫ s₂ :=
    congrArg (fun t => t.app ((γC).obj Z)) (θ.naturality ((γC).map f).op)
  let mixed := cmp X Y ⊗ₘ cmp Y' Z
  have balanceRight : switchLeft ≫ right Y' = switchRight ≫ right Y := calc
    _ = switchLeft ≫ (cmp X Y' ⊗ₘ cmp Y' Z) ≫ c₂ X Y' Z := rfl
    _ = ((t₁ ≫ cmp X Y') ⊗ₘ cmp Y' Z) ≫ c₂ X Y' Z := by
      dsimp only [switchLeft]
      rw [tensorHom_comp_tensorHom_assoc, Category.id_comp]
    _ = ((cmp X Y ≫ t₂) ⊗ₘ cmp Y' Z) ≫ c₂ X Y' Z := by rw [target_square]
    _ = mixed ≫ switchLeft₂ ≫ c₂ X Y' Z := by
      dsimp only [mixed, switchLeft₂]
      rw [tensorHom_comp_tensorHom_assoc, Category.comp_id]
    _ = mixed ≫ switchRight₂ ≫ c₂ X Y Z := congrArg (mixed ≫ ·) middle₂
    _ = (cmp X Y ⊗ₘ (cmp Y' Z ≫ s₂)) ≫ c₂ X Y Z := by
      dsimp only [mixed, switchRight₂]
      rw [tensorHom_comp_tensorHom_assoc, Category.comp_id]
    _ = (cmp X Y ⊗ₘ (s₁ ≫ cmp Y Z)) ≫ c₂ X Y Z := by rw [source_square]
    _ = switchRight ≫ (cmp X Y ⊗ₘ cmp Y Z) ≫ c₂ X Y Z := by
      dsimp only [switchRight]
      rw [tensorHom_comp_tensorHom_assoc, Category.id_comp]
  let : IsIso ((γC).map f) := Localization.inverts γC (weakEquivalences C) f hf
  let : IsIso t₁ := by dsimp only [t₁, tgt]; infer_instance
  let : IsIso s₁ := by dsimp only [s₁, src]; infer_instance
  let : IsIso switchLeft := by dsimp only [switchLeft]; infer_instance
  let : IsIso switchRight := by dsimp only [switchRight]; infer_instance
  change (left Y = right Y) ↔ (left Y' = right Y')
  constructor
  · intro eq
    exact (cancel_epi switchLeft).mp
      (balanceLeft.trans ((congrArg (switchRight ≫ ·) eq).trans balanceRight.symm))
  · intro eq
    exact (cancel_epi switchRight).mp
      (balanceLeft.symm.trans ((congrArg (switchLeft ≫ ·) eq).trans balanceRight))

private theorem map_comp_at_original (X Y Z : C) :
    choiceLeft q r h q₂ r₂ X Y Z = choiceRight q r h q₂ r₂ X Y Z := by
  let Yc := q.Q.obj Y
  let Yb := (B q r).obj Y
  let p : Yc ⟶ Y := q.q.app Y
  let i : Yc ⟶ Yb := r.r.app Yc
  let : IsCofibrant Yb := BifibrantEnrichedHomComparison.bifibrant_cofibrant q r Y
  let : IsFibrant Yb := BifibrantEnrichedHomComparison.bifibrant_fibrant q r Y
  have atB : choiceLeft q r h q₂ r₂ X Yb Z = choiceRight q r h q₂ r₂ X Yb Z :=
    derivedChoiceIso_map_comp_bifibrant_middle q r h q₂ r₂ X Yb Z
  have atC := (comp_iff_of_weak_middle q r h q₂ r₂ X Z i (r.r_trivialCofibration Yc).2).mpr atB
  exact (comp_iff_of_weak_middle q r h q₂ r₂ X Z p (q.q_trivialFibration Y).2).mp atC

/-- The actual choice comparison preserves full chosen composition at arbitrary localized
objects. The middle is compared along `Y ← QY → R(QY)` by the middle-generator law;
this theorem does not assert preservation of units or an enriched equivalence. -/
theorem derivedChoiceIso_map_comp (X Y Z : HC) :
    @eComp HV _ _ HC (enrichment q r h) X Y Z ≫
        ((derivedChoiceIso q q₂ r r₂ h).hom.app (op X)).app Z =
      (((derivedChoiceIso q q₂ r r₂ h).hom.app (op X)).app Y ⊗ₘ
        ((derivedChoiceIso q q₂ r r₂ h).hom.app (op Y)).app Z) ≫
      @eComp HV _ _ HC (enrichment q₂ r₂ h) X Y Z := by
  let objects := Localization.Construction.objEquiv (weakEquivalences C)
  obtain ⟨X, rfl⟩ := objects.surjective X
  obtain ⟨Y, rfl⟩ := objects.surjective Y
  obtain ⟨Z, rfl⟩ := objects.surjective Z
  exact map_comp_at_original q r h q₂ r₂ X Y Z

end HomotopicalAlgebra.EnrichedReplacementChoiceNaturality
