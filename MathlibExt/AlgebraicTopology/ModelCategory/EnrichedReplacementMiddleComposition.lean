/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Enriched.ProjectedEnrichedComposition
public import MathlibExt.AlgebraicTopology.ModelCategory.ChosenDerivedEnrichedComposition
public import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedReplacementChoiceNaturality

/-!
# Comparison of chosen compositions through an original bifibrant object

The map from the original full Hom to the chosen Hom respects the full projected
composition through a fibrant middle object. The proof uses the original square
`r(QY) ≫ R(qY) = qY ≫ rY` and balances the two inputs across the actual `qY`.
At a cofibrant source, bifibrant middle, and fibrant target, this computes the
composition comparison for two independently specified replacements.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe uV vV uC vC

open CategoryTheory CategoryTheory.Functor MonoidalCategory Opposite

namespace HomotopicalAlgebra.EnrichedReplacementChoiceNaturality

open ChosenDerivedEnrichedComposition ChosenEnrichedHomLocalization EnrichedReplacementChoiceIso
open BifibrantEnrichedHomComparison (bifibrant fromQ_app toR_app fromQ_toR)
open CategoryTheory.Enriched.ProjectedComposition

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [ModelCategory V]
  {C : Type uC} [Category.{vC} C] [ModelCategory C] [EnrichedOrdinaryCategory V C]
  [MonoidalCategory (weakEquivalences V).Localization] [(weakEquivalences V).Q.LaxMonoidal]

local notation "HC" => MorphismProperty.Localization (weakEquivalences C)
local notation "HV" => MorphismProperty.Localization (weakEquivalences V)
local notation "γC" => MorphismProperty.Q (weakEquivalences C)
local notation "γV" => MorphismProperty.Q (weakEquivalences V)

variable (q : CofibrantReplacementData (C := C)) (r : FibrantReplacementData (C := C))
  (h : HomClassCompatibility (V := V) (C := C))

private abbrev base (X : C) : C := (bifibrant q r).obj X
private abbrev into (X : C) : q.Q.obj X ⟶ base q r X := r.r.app (q.Q.obj X)
private abbrev out (X : C) : base q r X ⟶ r.R.obj X := r.R.map (q.q.app X)

private abbrev rawCoord (X Y : C) :
    (γV).obj (base q r X ⟶[V] base q r Y) ≅ (γV).obj (q.Q.obj X ⟶[V] r.R.obj Y) :=
  ((BifibrantEnrichedHomComparison.rawIso q r h).app (op X)).app Y

omit [MonoidalCategory (weakEquivalences V).Localization] [(weakEquivalences V).Q.LaxMonoidal] in
private theorem rawCoord_hom (X Y : C) :
    (rawCoord q r h X Y).hom = pre γV (into q r X) (base q r Y) ≫ post γV (q.Q.obj X) (out q r Y) :=
  (BifibrantEnrichedHomComparison.rawIso_app q r h X Y).trans ((γV).map_comp _ _)

omit [MonoidalCategory (weakEquivalences V).Localization] [(weakEquivalences V).Q.LaxMonoidal] in
private theorem homIso_to_raw (X Y : C) :
    (homIso q r h ((γC).obj X) ((γC).obj Y)).hom ≫ (rawCoord q r h X Y).hom =
      (valueIso q r h X Y).hom := by
  let e := ((BifibrantEnrichedHomComparison.derivedIso q r h).symm.app
    (op ((γC).obj X))).app ((γC).obj Y)
  let liftCoord :
      ((BifibrantEnrichedHomComparison.derived q r h).obj (op ((γC).obj X))).obj ((γC).obj Y) ≅
        (γV).obj (base q r X ⟶[V] base q r Y) := ((Localization.Lifting₂.iso (γC).op γC
    (weakEquivalences C).op (weakEquivalences C)
    (BifibrantEnrichedHomComparison.raw q r) (BifibrantEnrichedHomComparison.derived q r h)).app
      (op X)).app Y
  have hom_read : (homIso q r h ((γC).obj X) ((γC).obj Y)).hom = e.hom ≫ liftCoord.hom := by
    unfold homIso
    change e.hom ≫ 𝟙 _ ≫ liftCoord.hom = _
    rw [Category.id_comp]
  have lift_read : e.hom = (valueIso q r h X Y).hom ≫ (rawCoord q r h X Y).inv ≫ liftCoord.inv :=
    Localization.lift₂NatTrans_app_app (γC).op γC (weakEquivalences C).op (weakEquivalences C)
      (raw (V := V) q r) (BifibrantEnrichedHomComparison.raw q r)
      (derived q r h) (BifibrantEnrichedHomComparison.derived q r h)
      (BifibrantEnrichedHomComparison.rawIso q r h).inv (op X) Y
  rw [hom_read, lift_read]
  let v := valueIso q r h X Y
  let t := rawCoord q r h X Y
  change ((v.hom ≫ t.inv ≫ liftCoord.inv) ≫ liftCoord.hom) ≫ t.hom = v.hom
  calc
    _ = (v.hom ≫ t.inv) ≫ t.hom := by simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = _ := (Category.assoc _ _ _).trans
      ((congrArg (v.hom ≫ ·) t.inv_hom_id).trans (Category.comp_id _))

private abbrev pointMap (X Y : C) : (γV).obj (X ⟶[V] Y) ⟶
    ((derived q r h).obj (op ((γC).obj X))).obj ((γC).obj Y) :=
  ((originalToDerived q r h).app (op X)).app Y

omit [ModelCategory C] [MonoidalCategory (weakEquivalences V).Localization]
  [(weakEquivalences V).Q.LaxMonoidal] in
private theorem projected_identity_whisker {A X D : C} (a : A ⟶ X) (b : X ⟶ D) :
    (γV).map (eId V X) ≫ pre γV a X ≫ post γV A b =
      (γV).map (eHomEquiv V (a ≫ b)) := by
  have pointset : eId V X ≫ eHomWhiskerRight V a X ≫ eHomWhiskerLeft V A b =
      eHomEquiv V (a ≫ b) := by
    rw [← eHomEquiv_id V, ← Category.assoc, ReplacementEnrichedHomMap.element_whiskerRight,
      ReplacementEnrichedHomMap.element_whiskerLeft, Category.comp_id]
  rw [← pointset, (γV).map_comp, (γV).map_comp]

/-- In the chosen raw Q/R coordinates, the enriched unit is the projection of the actual
point-set word `q.app X ≫ r.app X`, preceded by the lax monoidal unit map. -/
theorem identity_valueIso (X : C) :
    @eId HV _ _ HC (enrichment q r h) ((γC).obj X) ≫ (valueIso q r h X X).hom =
      Functor.LaxMonoidal.ε γV ≫ (γV).map (eHomEquiv V (q.q.app X ≫ r.r.app X)) := by
  let pivot : ((derived q r h).obj (op ((γC).obj X))).obj ((γC).obj X) ≅
      (γV).obj (base q r X ⟶[V] base q r X) := homIso q r h ((γC).obj X) ((γC).obj X)
  let coord := valueIso q r h X X
  let raw := rawCoord q r h X X
  let ε := Functor.LaxMonoidal.ε γV
  let unit := @eId HV _ _ HC (enrichment q r h) ((γC).obj X)
  let projected := (γV).map (eId V (base q r X))
  have read : unit = ε ≫ projected ≫ pivot.inv := identity_formula q r h ((γC).obj X)
  have forget : pivot.inv ≫ coord.hom = raw.hom :=
    (congrArg (pivot.inv ≫ ·) (homIso_to_raw q r h X X).symm).trans (pivot.inv_hom_id_assoc _)
  have actual : into q r X ≫ out q r X = q.q.app X ≫ r.r.app X := by
    simpa only [fromQ_app, toR_app] using fromQ_toR q r X
  change unit ≫ coord.hom = _
  calc
    _ = (ε ≫ projected ≫ pivot.inv) ≫ coord.hom := congrArg (· ≫ coord.hom) read
    _ = ε ≫ projected ≫ pivot.inv ≫ coord.hom := by simp only [Category.assoc]
    _ = ε ≫ projected ≫ raw.hom := congrArg (fun k => ε ≫ projected ≫ k) forget
    _ = ε ≫ projected ≫ pre γV (into q r X) (base q r X) ≫ post γV (q.Q.obj X) (out q r X) :=
      congrArg (fun k => ε ≫ projected ≫ k) (rawCoord_hom q r h X X)
    _ = ε ≫ (γV).map (eHomEquiv V (into q r X ≫ out q r X)) :=
      congrArg (ε ≫ ·) (projected_identity_whisker (into q r X) (out q r X))
    _ = _ := congrArg (fun w => ε ≫ (γV).map (eHomEquiv V w)) actual

/-- The actual map from the full original Hom sends the projected original identity to the
independently constructed chosen unit. No cofibrancy or fibrancy of `X` is needed. -/
theorem originalToDerived_map_id (X : C) :
    Functor.LaxMonoidal.ε γV ≫ (γV).map (eId V X) ≫
        ((originalToDerived q r h).app (op X)).app X =
      @eId HV _ _ HC (enrichment q r h) ((γC).obj X) := by
  let coord := valueIso q r h X X
  let p := pointMap q r h X X
  let a : q.Q.obj X ⟶ X := q.q.app X
  let b : X ⟶ r.R.obj X := r.r.app X
  let ε := Functor.LaxMonoidal.ε γV
  let projected := (γV).map (eId V X)
  let word := (γV).map (eHomWhiskerRight V a X ≫ eHomWhiskerLeft V (q.Q.obj X) b)
  have read : p ≫ coord.hom = pre γV a X ≫ post γV (q.Q.obj X) b := by
    change (word ≫ coord.inv) ≫ coord.hom = _
    exact (Category.assoc _ _ _).trans ((congrArg (word ≫ ·) coord.inv_hom_id).trans
      ((Category.comp_id _).trans ((γV).map_comp _ _)))
  apply (cancel_mono coord.hom).mp
  change (ε ≫ projected ≫ p) ≫ coord.hom = _
  calc
    _ = ε ≫ projected ≫ p ≫ coord.hom := by simp only [Category.assoc]
    _ = ε ≫ projected ≫ pre γV a X ≫ post γV (q.Q.obj X) b :=
      congrArg (fun k => ε ≫ projected ≫ k) read
    _ = ε ≫ (γV).map (eHomEquiv V (a ≫ b)) :=
      congrArg (ε ≫ ·) (projected_identity_whisker a b)
    _ = _ := (identity_valueIso q r h X).symm

private abbrev intoBase (X Y : C) :
    (γV).obj (X ⟶[V] Y) ⟶ (γV).obj (base q r X ⟶[V] base q r Y) :=
  pointMap q r h X Y ≫ (homIso q r h ((γC).obj X) ((γC).obj Y)).hom

omit [MonoidalCategory (weakEquivalences V).Localization] [(weakEquivalences V).Q.LaxMonoidal] in
private theorem intoBase_raw (X Y : C) :
    intoBase q r h X Y ≫ pre γV (into q r X) (base q r Y) ≫ post γV (q.Q.obj X) (out q r Y) =
      pre γV (q.q.app X) Y ≫ post γV (q.Q.obj X) (r.r.app Y) := by
  let coord := valueIso q r h X Y
  let p : (γV).obj (X ⟶[V] Y) ⟶ (γV).obj (q.Q.obj X ⟶[V] r.R.obj Y) :=
    (γV).map (eHomWhiskerRight V (q.q.app X) Y ≫ eHomWhiskerLeft V (q.Q.obj X) (r.r.app Y))
  let k := pointMap q r h X Y
  let d : ((derived q r h).obj (op ((γC).obj X))).obj ((γC).obj Y) ⟶
      (γV).obj (base q r X ⟶[V] base q r Y) :=
    (homIso q r h ((γC).obj X) ((γC).obj Y)).hom
  calc
    _ = (k ≫ d) ≫ (rawCoord q r h X Y).hom :=
      congrArg (fun z => (k ≫ d) ≫ z) (rawCoord_hom q r h X Y).symm
    _ = k ≫ d ≫ (rawCoord q r h X Y).hom := Category.assoc _ _ _
    _ = k ≫ coord.hom := congrArg (k ≫ ·) (homIso_to_raw q r h X Y)
    _ = _ := by
      change (p ≫ coord.inv) ≫ coord.hom = _
      exact (Category.assoc _ _ _).trans ((congrArg (p ≫ ·) coord.inv_hom_id).trans
        ((Category.comp_id p).trans ((γV).map_comp _ _)))

private theorem intoBase_comp (X Y Z : C) [IsFibrant Y] :
    (intoBase q r h X Y ⊗ₘ intoBase q r h Y Z) ≫ comp γV (base q r X) (base q r Y) (base q r Z) =
      comp γV X Y Z ≫ intoBase q r h X Z := by
  let qX : q.Q.obj X ⟶ X := q.q.app X
  let qY : q.Q.obj Y ⟶ Y := q.q.app Y
  let rY : Y ⟶ r.R.obj Y := r.r.app Y
  let rZ : Z ⟶ r.R.obj Z := r.r.app Z
  let B := base q r
  let aX := into q r X
  let aY := into q r Y
  let bY := out q r Y
  let bZ := out q r Z
  let k := intoBase q r h
  let : IsCofibrant (q.Q.obj X) := q.q_cofibrant X
  let : Fibration qY := (fibration_iff _).mpr (q.q_trivialFibration Y).1
  let : IsFibrant (q.Q.obj Y) := isFibrant_of_fibration qY
  let : WeakEquivalence qY := (weakEquivalence_iff _).mpr (q.q_trivialFibration Y).2
  let : IsFibrant (B Y) := r.r_fibrant (q.Q.obj Y)
  let : IsFibrant (r.R.obj Y) := r.r_fibrant Y
  let : WeakEquivalence bY := (weakEquivalence_iff _).mpr
    (r.r_map_weak (q.q.app Y) (q.q_trivialFibration Y).2)
  let : IsIso (post γV (q.Q.obj X) qY) := Localization.inverts γV (weakEquivalences V) _
    (hom_target_weak h (q.Q.obj X) qY)
  let : IsIso (post γV (q.Q.obj X) bY) := Localization.inverts γV (weakEquivalences V) _
    (hom_target_weak h (q.Q.obj X) bY)
  let cut := pre γV qX Y ≫ inv (post γV (q.Q.obj X) qY)
  have undo : cut ≫ post γV (q.Q.obj X) qY = pre γV qX Y := by
    dsimp only [cut]
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have square : aY ≫ bY = qY ≫ rY := by
    simpa only [fromQ_app, toR_app] using fromQ_toR q r Y
  have liftLeft : k X Y ≫ pre γV aX (B Y) = cut ≫ post γV (q.Q.obj X) aY := by
    apply (cancel_mono (post γV (q.Q.obj X) bY)).mp
    calc
      _ = pre γV qX Y ≫ post γV (q.Q.obj X) rY :=
        (Category.assoc _ _ _).trans (intoBase_raw q r h X Y)
      _ = (cut ≫ post γV (q.Q.obj X) qY) ≫ post γV (q.Q.obj X) rY :=
        congrArg (· ≫ _) undo.symm
      _ = _ := by
        rw [Category.assoc cut, Category.assoc cut, post_comp γV _ qY rY,
          post_comp γV _ aY bY, square]
  have slideRight : (k Y Z ≫ post γV (B Y) bZ) ≫ pre γV aY (r.R.obj Z) =
      pre γV qY Z ≫ post γV (q.Q.obj Y) rZ := by
    rw [Category.assoc, exchange]
    exact intoBase_raw q r h Y Z
  let finalMap := pre γV aX (B Z) ≫ post γV (q.Q.obj X) bZ
  let : IsIso finalMap := by
    change IsIso (pre γV (into q r X) (base q r Z) ≫ post γV (q.Q.obj X) (out q r Z))
    rw [← rawCoord_hom q r h]
    infer_instance
  apply (cancel_mono finalMap).mp
  calc
    _ = ((k X Y ≫ pre γV aX (B Y)) ⊗ₘ (k Y Z ≫ post γV (B Y) bZ)) ≫
        comp γV (q.Q.obj X) (B Y) (r.R.obj Z) := by
      simpa only [finalMap, Category.assoc] using outer_inputs aX bZ (k X Y) (k Y Z)
    _ = ((cut ≫ post γV (q.Q.obj X) aY) ⊗ₘ (k Y Z ≫ post γV (B Y) bZ)) ≫
        comp γV (q.Q.obj X) (B Y) (r.R.obj Z) := by rw [liftLeft]
    _ = (cut ⊗ₘ ((k Y Z ≫ post γV (B Y) bZ) ≫ pre γV aY (r.R.obj Z))) ≫
        comp γV (q.Q.obj X) (q.Q.obj Y) (r.R.obj Z) := middle_inputs aY cut _
    _ = (cut ⊗ₘ (pre γV qY Z ≫ post γV (q.Q.obj Y) rZ)) ≫
        comp γV (q.Q.obj X) (q.Q.obj Y) (r.R.obj Z) := by rw [slideRight]
    _ = ((cut ≫ post γV (q.Q.obj X) qY) ⊗ₘ post γV Y rZ) ≫
        comp γV (q.Q.obj X) Y (r.R.obj Z) := by
      rw [← exchange γV qY rZ]
      exact (middle_inputs qY cut (post γV Y rZ)).symm
    _ = (pre γV qX Y ⊗ₘ post γV Y rZ) ≫ comp γV (q.Q.obj X) Y (r.R.obj Z) := by rw [undo]
    _ = comp γV X Y Z ≫ pre γV qX Z ≫ post γV (q.Q.obj X) rZ := (outer qX rZ).symm
    _ = _ := by
      change _ = (comp γV X Y Z ≫ intoBase q r h X Z) ≫ finalMap
      rw [Category.assoc]
      exact congrArg (comp γV X Y Z ≫ ·) (intoBase_raw q r h X Z).symm

private abbrev chosenComp (X Y Z : C) :=
  @eComp HV _ _ HC (enrichment q r h) ((γC).obj X) ((γC).obj Y) ((γC).obj Z)

/-- The map from the original full Hom preserves the chosen composition through a fibrant
middle object. The two outside objects need not be cofibrant or fibrant for this equation. -/
theorem originalToDerived_map_comp (X Y Z : C) [IsFibrant Y] :
    comp γV X Y Z ≫ ((originalToDerived q r h).app (op X)).app Z =
      (((originalToDerived q r h).app (op X)).app Y ⊗ₘ
        ((originalToDerived q r h).app (op Y)).app Z) ≫
      @eComp HV _ _ HC (enrichment q r h) ((γC).obj X) ((γC).obj Y) ((γC).obj Z) := by
  let i (U T : C) : ((derived q r h).obj (op ((γC).obj U))).obj ((γC).obj T) ≅
      (γV).obj (base q r U ⟶[V] base q r T) := homIso q r h ((γC).obj U) ((γC).obj T)
  let input := pointMap q r h X Y ⊗ₘ pointMap q r h Y Z
  let pc := comp γV (base q r X) (base q r Y) (base q r Z)
  let comparison := (i X Y).hom ⊗ₘ (i Y Z).hom
  have read : chosenComp q r h X Y Z = comparison ≫ pc ≫ (i X Z).inv := by
    have formula := composition_formula q r h ((γC).obj X) ((γC).obj Y) ((γC).obj Z)
    change chosenComp q r h X Y Z = comparison ≫ Functor.LaxMonoidal.μ γV _ _ ≫
      (γV).map (eComp V (base q r X) (base q r Y) (base q r Z)) ≫ (i X Z).inv at formula
    exact formula.trans (by simp only [pc, Enriched.ProjectedComposition.comp, Category.assoc])
  have read_hom : chosenComp q r h X Y Z ≫ (i X Z).hom = comparison ≫ pc := by
    rw [read]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply (cancel_mono (i X Z).hom).mp
  calc
    _ = comp γV X Y Z ≫ intoBase q r h X Z := Category.assoc _ _ _
    _ = (intoBase q r h X Y ⊗ₘ intoBase q r h Y Z) ≫ pc := (intoBase_comp q r h X Y Z).symm
    _ = (input ≫ comparison) ≫ pc := by rw [tensorHom_comp_tensorHom]
    _ = input ≫ chosenComp q r h X Y Z ≫ (i X Z).hom :=
      (Category.assoc _ _ _).trans (congrArg (input ≫ ·) read_hom.symm)
    _ = _ := (Category.assoc _ _ _).symm

omit [MonoidalCategory (weakEquivalences V).Localization] [(weakEquivalences V).Q.LaxMonoidal] in
private theorem pointMap_isIso (X Y : C) [IsCofibrant X] [IsFibrant Y] :
    IsIso (pointMap q r h X Y) := by
  let f := ReplacementEnrichedHomMap.homMap (V := V) q.q r.r X Y
  let : IsIso ((γV).map f) := Localization.inverts γV (weakEquivalences V) f
    (replacementHomMap_weak q r h X Y)
  change IsIso ((γV).map f ≫ (valueIso q r h X Y).inv)
  infer_instance

variable (q₂ : CofibrantReplacementData (C := C)) (r₂ : FibrantReplacementData (C := C))

/-- The actual replacement-choice comparison preserves full composition at a cofibrant source,
bifibrant middle, and fibrant target. This is an equation for the independently constructed
compositions, not a transport of both compositions from a fixed reference. -/
theorem derivedChoiceIso_map_comp_at_bifibrant_middle (X Y Z : C)
    [IsCofibrant X] [IsCofibrant Y] [IsFibrant Y] [IsFibrant Z] :
    @eComp HV _ _ HC (enrichment q r h) ((γC).obj X) ((γC).obj Y) ((γC).obj Z) ≫
        ((derivedChoiceIso q q₂ r r₂ h).hom.app (op ((γC).obj X))).app ((γC).obj Z) =
      (((derivedChoiceIso q q₂ r r₂ h).hom.app (op ((γC).obj X))).app ((γC).obj Y) ⊗ₘ
        ((derivedChoiceIso q q₂ r r₂ h).hom.app (op ((γC).obj Y))).app ((γC).obj Z)) ≫
      @eComp HV _ _ HC (enrichment q₂ r₂ h) ((γC).obj X) ((γC).obj Y) ((γC).obj Z) := by
  let orig₁ := pointMap q r h
  let orig₂ := pointMap q₂ r₂ h
  let cmp (U T : C) := ((derivedChoiceIso q q₂ r r₂ h).hom.app (op ((γC).obj U))).app ((γC).obj T)
  let c₁ := chosenComp q r h X Y Z
  let c₂ := chosenComp q₂ r₂ h X Y Z
  let pc := comp γV X Y Z
  have square (U T : C) : orig₁ U T ≫ cmp U T = orig₂ U T :=
    congrArg (fun morphism => (morphism.app (op U)).app T) (originalToDerived_choice q q₂ r r₂ h)
  let : IsIso (orig₁ X Y) := pointMap_isIso q r h X Y
  let : IsIso (orig₁ Y Z) := pointMap_isIso q r h Y Z
  change c₁ ≫ cmp X Z = (cmp X Y ⊗ₘ cmp Y Z) ≫ c₂
  apply (cancel_epi (orig₁ X Y ⊗ₘ orig₁ Y Z)).mp
  calc
    _ = ((orig₁ X Y ⊗ₘ orig₁ Y Z) ≫ c₁) ≫ cmp X Z := (Category.assoc _ _ _).symm
    _ = (pc ≫ orig₁ X Z) ≫ cmp X Z :=
      congrArg (· ≫ cmp X Z) (originalToDerived_map_comp q r h X Y Z).symm
    _ = pc ≫ orig₂ X Z := (Category.assoc _ _ _).trans (congrArg (pc ≫ ·) (square X Z))
    _ = (orig₂ X Y ⊗ₘ orig₂ Y Z) ≫ c₂ := originalToDerived_map_comp q₂ r₂ h X Y Z
    _ = ((orig₁ X Y ⊗ₘ orig₁ Y Z) ≫ (cmp X Y ⊗ₘ cmp Y Z)) ≫ c₂ := by
      rw [tensorHom_comp_tensorHom, square X Y, square Y Z]
    _ = _ := Category.assoc _ _ _

end HomotopicalAlgebra.EnrichedReplacementChoiceNaturality
