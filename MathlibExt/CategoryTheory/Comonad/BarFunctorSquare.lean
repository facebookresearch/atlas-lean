/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Comonad.FunctorSquare
public import MathlibExt.CategoryTheory.Comonad.BarResolutionMap
public import MathlibExt.AlgebraicTopology.SimplicialObject.HomOfComponents
public import MathlibExt.AlgebraicTopology.SimplicialObject.AugmentedWhiskering

/-!
# Bar maps of category-changing comonad squares

Native horizontal square composition compares every iterated comonad power across the
given functor. Counit and comultiplication compatibility imply compatibility with all
existing bar faces and degeneracies. The native degree-map constructor then gives an
augmented map from the functor-applied source bar to the target bar.

The point map is the identity. The construction retains coefficient naturality and the
native unit and composition comparisons for augmented whiskering.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

universe uC vC uD vD uE vE

namespace CategoryTheory.Comonad

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  {G : Comonad C} {H : Comonad D} {F : C ⥤ D}

namespace FunctorSquare

/-- Native horizontal composition iterates the given square over the existing powers. -/
def power (s : FunctorSquare G H F) : (n : ℕ) →
    TwoSquare (comonadPow G n) F F (comonadPow H n)
  | 0 => (Functor.leftUnitor F).hom ≫ (Functor.rightUnitor F).inv
  | n + 1 => TwoSquare.hComp s.toTwoSquare (power s n)

/-- The zeroth power comparison has identity components. -/
@[simp]
theorem power_zero_app (s : FunctorSquare G H F) (X : C) :
    (power s 0).app X = 𝟙 (F.obj X) := by
  simp only [power, NatTrans.comp_app, Functor.leftUnitor_hom_app,
    Functor.rightUnitor_inv_app, Category.comp_id]

/-- Native horizontal square composition gives the successor component. -/
theorem power_succ_app (s : FunctorSquare G H F) (n : ℕ) (X : C) :
    (power s (n + 1)).app X =
      (power s n).app (G.obj X) ≫ (comonadPow H n).map (s.app X) := by
  simp only [power, TwoSquare.hComp, NatTrans.comp_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Category.id_comp, Category.comp_id]

/-- The first power comparison is the actual input square. -/
@[simp]
theorem power_one_app (s : FunctorSquare G H F) (X : C) : (power s 1).app X = s.app X :=
  (power_succ_app s 0 X).trans
    ((congrArg (fun f => f ≫ (comonadPow H 0).map (s.app X)))
      (power_zero_app s (G.obj X))).trans (Category.id_comp _)

/-- The second power comparison retains both actual square components. -/
theorem power_two_app (s : FunctorSquare G H F) (X : C) :
    (power s 2).app X = s.app (G.obj X) ≫ H.map (s.app X) :=
  (power_succ_app s 1 X).trans
    (congrArg (fun f => f ≫ (comonadPow H 1).map (s.app X)) (power_one_app s (G.obj X)))

/-- The two innermost square components can be grouped before applying an outer power. -/
theorem power_two_step (s : FunctorSquare G H F) (n : ℕ) (X : C) :
    (power s (n + 2)).app X = (power s n).app (G.obj (G.obj X)) ≫
      (comonadPow H n).map ((power s 2).app X) := by
  calc
    _ = ((power s n).app (G.obj (G.obj X)) ≫
        (comonadPow H n).map (s.app (G.obj X))) ≫
          (comonadPow H n).map (H.map (s.app X)) :=
      (power_succ_app s (n + 1) X).trans
        (congrArg (fun f => f ≫ (comonadPow H (n + 1)).map (s.app X))
          (power_succ_app s n (G.obj X)))
    _ = (power s n).app (G.obj (G.obj X)) ≫
        (comonadPow H n).map (s.app (G.obj X) ≫ H.map (s.app X)) := by
      rw [(comonadPow H n).map_comp]
      exact Category.assoc _ _ _
    _ = _ := congrArg (fun f => (power s n).app (G.obj (G.obj X)) ≫
        (comonadPow H n).map f) (power_two_app s X).symm

/-- The original comultiplication law is the second-power comparison square. -/
theorem power_two_comultiplication (s : FunctorSquare G H F) (X : C) :
    F.map (G.δ.app X) ≫ (power s 2).app X = s.app X ≫ H.δ.app (F.obj X) :=
  (congrArg (fun f => F.map (G.δ.app X) ≫ f) (power_two_app s X)).trans
    (s.comultiplication X).symm

/-- Each iterated square is natural in the actual coefficient map. -/
@[reassoc]
theorem power_naturality (s : FunctorSquare G H F) (n : ℕ) {X Y : C} (f : X ⟶ Y) :
    F.map ((comonadPow G n).map f) ≫ (power s n).app Y =
      (power s n).app X ≫ (comonadPow H n).map (F.map f) :=
  (power s n).naturality f

private theorem powerComm_naturality (J : Comonad C) (n : ℕ) {X Y : C} (f : X ⟶ Y) :
    (comonadPow J (n + 1)).map f ≫ eqToHom (comonadPow_succ_obj_eq J n Y) =
      eqToHom (comonadPow_succ_obj_eq J n X) ≫ J.map ((comonadPow J n).map f) := by
  induction n generalizing X Y with
  | zero =>
      change J.map f ≫ 𝟙 _ = 𝟙 _ ≫ J.map f
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  | succ n ih => exact ih (J.map f)

/-- The outer component formula retains the canonical successor-power transports. -/
theorem power_outer_app (s : FunctorSquare G H F) (n : ℕ) (X : C) :
    (power s (n + 1)).app X ≫ eqToHom (comonadPow_succ_obj_eq H n (F.obj X)) =
      F.map (eqToHom (comonadPow_succ_obj_eq G n X)) ≫
        s.app ((comonadPow G n).obj X) ≫ H.map ((power s n).app X) := by
  induction n generalizing X with
  | zero =>
      change (power s 1).app X ≫ 𝟙 _ = F.map (𝟙 _) ≫ s.app X ≫ H.map ((power s 0).app X)
      simp only [power_one_app, power_zero_app, F.map_id, H.map_id,
        Category.id_comp, Category.comp_id]
  | succ n ih =>
      calc
        _ = ((power s (n + 1)).app (G.obj X) ≫
            (comonadPow H (n + 1)).map (s.app X)) ≫
              eqToHom (comonadPow_succ_obj_eq H n (H.obj (F.obj X))) :=
          congrArg (fun f => f ≫ eqToHom (comonadPow_succ_obj_eq H (n + 1) (F.obj X)))
            (power_succ_app s (n + 1) X)
        _ = (power s (n + 1)).app (G.obj X) ≫
            (eqToHom (comonadPow_succ_obj_eq H n (F.obj (G.obj X))) ≫
              H.map ((comonadPow H n).map (s.app X))) :=
          (Category.assoc _ _ _).trans
            (congrArg (fun f => (power s (n + 1)).app (G.obj X) ≫ f)
              (powerComm_naturality H n (s.app X)))
        _ = ((power s (n + 1)).app (G.obj X) ≫
            eqToHom (comonadPow_succ_obj_eq H n (F.obj (G.obj X)))) ≫
              H.map ((comonadPow H n).map (s.app X)) := (Category.assoc _ _ _).symm
        _ = (F.map (eqToHom (comonadPow_succ_obj_eq G n (G.obj X))) ≫
            s.app ((comonadPow G n).obj (G.obj X)) ≫ H.map ((power s n).app (G.obj X))) ≫
              H.map ((comonadPow H n).map (s.app X)) :=
          congrArg (fun f => f ≫ H.map ((comonadPow H n).map (s.app X))) (ih (G.obj X))
        _ = F.map (eqToHom (comonadPow_succ_obj_eq G n (G.obj X))) ≫
            s.app ((comonadPow G n).obj (G.obj X)) ≫
              H.map ((power s n).app (G.obj X) ≫ (comonadPow H n).map (s.app X)) := by
          rw [H.map_comp]
          simp only [Category.assoc]
        _ = _ := congrArg (fun f => F.map (eqToHom (comonadPow_succ_obj_eq G n (G.obj X))) ≫
            s.app ((comonadPow G n).obj (G.obj X)) ≫ H.map f) (power_succ_app s n X).symm

/-- Every existing counit-insertion face commutes with the power square. -/
theorem power_epsilonAtPos (s : FunctorSquare G H F) (n : ℕ) :
    ∀ (i : Fin (n + 1)) (X : C),
      F.map (epsilonAtPos G n i X) ≫ (power s n).app X =
        (power s (n + 1)).app X ≫ epsilonAtPos H n i (F.obj X) := by
  induction n with
  | zero =>
      intro i X
      change F.map (G.ε.app X) ≫ (power s 0).app X =
        (power s 1).app X ≫ H.ε.app (F.obj X)
      simpa only [power_zero_app, power_one_app, Category.comp_id] using (s.counit X).symm
  | succ n ih =>
      intro i X
      refine Fin.cases ?_ (fun i => ?_) i
      · change F.map ((comonadPow G (n + 1)).map (G.ε.app X)) ≫
          (power s (n + 1)).app X = (power s (n + 2)).app X ≫
            (comonadPow H (n + 1)).map (H.ε.app (F.obj X))
        calc
          _ = (power s (n + 1)).app (G.obj X) ≫
              (comonadPow H (n + 1)).map (F.map (G.ε.app X)) :=
            power_naturality s (n + 1) (G.ε.app X)
          _ = (power s (n + 1)).app (G.obj X) ≫
              (comonadPow H (n + 1)).map (s.app X ≫ H.ε.app (F.obj X)) :=
            congrArg (fun f => (power s (n + 1)).app (G.obj X) ≫
              (comonadPow H (n + 1)).map f) (s.counit X).symm
          _ = ((power s (n + 1)).app (G.obj X) ≫
              (comonadPow H (n + 1)).map (s.app X)) ≫
                (comonadPow H (n + 1)).map (H.ε.app (F.obj X)) := by
            simp only [(comonadPow H (n + 1)).map_comp, Category.assoc]
          _ = _ := congrArg (fun f => f ≫
              (comonadPow H (n + 1)).map (H.ε.app (F.obj X)))
            (power_succ_app s (n + 1) X).symm
      · change F.map (epsilonAtPos G n i (G.obj X)) ≫ (power s (n + 1)).app X =
          (power s (n + 2)).app X ≫ epsilonAtPos H n i (H.obj (F.obj X))
        have hn := epsilonAtPos_naturality H n i (s.app X)
        calc
          _ = F.map (epsilonAtPos G n i (G.obj X)) ≫
              ((power s n).app (G.obj X) ≫ (comonadPow H n).map (s.app X)) :=
            congrArg (fun f => F.map (epsilonAtPos G n i (G.obj X)) ≫ f)
              (power_succ_app s n X)
          _ = (F.map (epsilonAtPos G n i (G.obj X)) ≫
              (power s n).app (G.obj X)) ≫ (comonadPow H n).map (s.app X) :=
            (Category.assoc _ _ _).symm
          _ = ((power s (n + 1)).app (G.obj X) ≫ epsilonAtPos H n i (F.obj (G.obj X))) ≫
              (comonadPow H n).map (s.app X) :=
            congrArg (fun f => f ≫ (comonadPow H n).map (s.app X)) (ih i (G.obj X))
          _ = (power s (n + 1)).app (G.obj X) ≫
              ((comonadPow H (n + 1)).map (s.app X) ≫
                epsilonAtPos H n i (H.obj (F.obj X))) :=
            (Category.assoc _ _ _).trans
              (congrArg (fun f => (power s (n + 1)).app (G.obj X) ≫ f) hn.symm)
          _ = ((power s (n + 1)).app (G.obj X) ≫
              (comonadPow H (n + 1)).map (s.app X)) ≫
                epsilonAtPos H n i (H.obj (F.obj X)) := (Category.assoc _ _ _).symm
          _ = _ := congrArg (fun f => f ≫ epsilonAtPos H n i (H.obj (F.obj X)))
            (power_succ_app s (n + 1) X).symm

/-- Every existing comultiplication-insertion degeneracy commutes with the power square. -/
theorem power_deltaAtPos (s : FunctorSquare G H F) (n : ℕ) :
    ∀ (i : Fin n) (X : C),
      F.map (deltaAtPos G n i X) ≫ (power s (n + 1)).app X =
        (power s n).app X ≫ deltaAtPos H n i (F.obj X) := by
  induction n with
  | zero => intro i X; exact Fin.elim0 i
  | succ n ih =>
      intro i X
      refine Fin.cases ?_ (fun i => ?_) i
      · change F.map ((comonadPow G n).map (G.δ.app X)) ≫ (power s (n + 2)).app X =
          (power s (n + 1)).app X ≫ (comonadPow H n).map (H.δ.app (F.obj X))
        calc
          _ = F.map ((comonadPow G n).map (G.δ.app X)) ≫
              ((power s n).app (G.obj (G.obj X)) ≫
                (comonadPow H n).map ((power s 2).app X)) :=
            congrArg (fun f => F.map ((comonadPow G n).map (G.δ.app X)) ≫ f)
              (power_two_step s n X)
          _ = (F.map ((comonadPow G n).map (G.δ.app X)) ≫
              (power s n).app (G.obj (G.obj X))) ≫
                (comonadPow H n).map ((power s 2).app X) := (Category.assoc _ _ _).symm
          _ = ((power s n).app (G.obj X) ≫ (comonadPow H n).map (F.map (G.δ.app X))) ≫
              (comonadPow H n).map ((power s 2).app X) :=
            congrArg (fun f => f ≫ (comonadPow H n).map ((power s 2).app X))
              (power_naturality s n (G.δ.app X))
          _ = (power s n).app (G.obj X) ≫
              (comonadPow H n).map (F.map (G.δ.app X) ≫ (power s 2).app X) := by
            rw [(comonadPow H n).map_comp]
            exact Category.assoc _ _ _
          _ = (power s n).app (G.obj X) ≫
              (comonadPow H n).map (s.app X ≫ H.δ.app (F.obj X)) :=
            congrArg (fun f => (power s n).app (G.obj X) ≫ (comonadPow H n).map f)
              (power_two_comultiplication s X)
          _ = ((power s n).app (G.obj X) ≫ (comonadPow H n).map (s.app X)) ≫
              (comonadPow H n).map (H.δ.app (F.obj X)) := by
            simp only [(comonadPow H n).map_comp, Category.assoc]
          _ = _ := congrArg (fun f => f ≫ (comonadPow H n).map (H.δ.app (F.obj X)))
            (power_succ_app s n X).symm
      · change F.map (deltaAtPos G n i (G.obj X)) ≫ (power s (n + 2)).app X =
          (power s (n + 1)).app X ≫ deltaAtPos H n i (H.obj (F.obj X))
        have hn := deltaAtPos_naturality H n i (s.app X)
        calc
          _ = F.map (deltaAtPos G n i (G.obj X)) ≫
              ((power s (n + 1)).app (G.obj X) ≫
                (comonadPow H (n + 1)).map (s.app X)) :=
            congrArg (fun f => F.map (deltaAtPos G n i (G.obj X)) ≫ f)
              (power_succ_app s (n + 1) X)
          _ = (F.map (deltaAtPos G n i (G.obj X)) ≫
              (power s (n + 1)).app (G.obj X)) ≫
                (comonadPow H (n + 1)).map (s.app X) := (Category.assoc _ _ _).symm
          _ = ((power s n).app (G.obj X) ≫ deltaAtPos H n i (F.obj (G.obj X))) ≫
              (comonadPow H (n + 1)).map (s.app X) :=
            congrArg (fun f => f ≫ (comonadPow H (n + 1)).map (s.app X)) (ih i (G.obj X))
          _ = (power s n).app (G.obj X) ≫
              ((comonadPow H n).map (s.app X) ≫ deltaAtPos H n i (H.obj (F.obj X))) :=
            (Category.assoc _ _ _).trans
              (congrArg (fun f => (power s n).app (G.obj X) ≫ f) hn.symm)
          _ = ((power s n).app (G.obj X) ≫ (comonadPow H n).map (s.app X)) ≫
              deltaAtPos H n i (H.obj (F.obj X)) := (Category.assoc _ _ _).symm
          _ = _ := congrArg (fun f => f ≫ deltaAtPos H n i (H.obj (F.obj X)))
            (power_succ_app s n X).symm

/-- Reversing the insertion indices retains the standard bar face square. -/
theorem power_cobarEpsilonAtPos (s : FunctorSquare G H F) (n : ℕ)
    (i : Fin (n + 1)) (X : C) :
    F.map (cobarEpsilonAtPos G n i X) ≫ (power s n).app X =
      (power s (n + 1)).app X ≫ cobarEpsilonAtPos H n i (F.obj X) :=
  power_epsilonAtPos s n i.rev X

/-- Reversing the insertion indices retains the standard bar degeneracy square. -/
theorem power_cobarDeltaAtPos (s : FunctorSquare G H F) (n : ℕ) (i : Fin n) (X : C) :
    F.map (cobarDeltaAtPos G n i X) ≫ (power s (n + 1)).app X =
      (power s n).app X ≫ cobarDeltaAtPos H n i (F.obj X) :=
  power_deltaAtPos s n i.rev X

section Composition

variable {E : Type uE} [Category.{vE} E] {I : Comonad E} {K : D ⥤ E}

/-- Native square interchange composes the power comparisons across successive functors. -/
theorem power_comp (s : FunctorSquare G H F) (t : FunctorSquare H I K) (n : ℕ) :
    power (comp s t) n = TwoSquare.vComp (power s n) (power t n) := by
  induction n with
  | zero =>
      apply NatTrans.ext
      funext X
      simp only [power, TwoSquare.vComp, NatTrans.comp_app, Functor.associator_hom_app,
        Functor.associator_inv_app, Functor.leftUnitor_hom_app, Functor.rightUnitor_inv_app,
        Functor.whiskerLeft_app, Functor.whiskerRight_app, K.map_id,
        Category.id_comp, Category.comp_id]
  | succ n ih =>
      change TwoSquare.hComp (TwoSquare.vComp s.toTwoSquare t.toTwoSquare)
        (power (comp s t) n) =
          TwoSquare.vComp (TwoSquare.hComp s.toTwoSquare (power s n))
            (TwoSquare.hComp t.toTwoSquare (power t n))
      rw [ih]
      exact (TwoSquare.hCompVCompHComp s.toTwoSquare (power s n) t.toTwoSquare (power t n)).symm

/-- The component of a composed power square retains both actual maps. -/
theorem power_comp_app (s : FunctorSquare G H F) (t : FunctorSquare H I K) (n : ℕ) (X : C) :
    (power (comp s t) n).app X = K.map ((power s n).app X) ≫ (power t n).app (F.obj X) := by
  have h := congrArg (fun f => f.app X) (power_comp s t n)
  simpa only [TwoSquare.vComp, NatTrans.comp_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Category.id_comp, Category.comp_id] using h

end Composition

/-- The same-category specialization is the existing native comonad-morphism power map. -/
theorem power_ofHom_app {G H : Comonad C} (f : G ⟶ H) (n : ℕ) (X : C) :
    (power (ofHom f) n).app X = (powerMap f n).app X := by
  induction n generalizing X with
  | zero => exact power_zero_app (ofHom f) X
  | succ n ih =>
      exact (power_succ_app (ofHom f) n X).trans
        ((congrArg (fun a => a ≫ (comonadPow H n).map ((ofHom f).app X)) (ih (G.obj X))).trans
          ((congrArg (fun a => (powerMap f n).app (G.obj X) ≫ (comonadPow H n).map a)
            (ofHom_app f X)).trans (powerMap_succ_app f n X).symm))

/-- The identity square retains the identity map in every power. -/
@[simp]
theorem power_id_app (G : Comonad C) (n : ℕ) (X : C) :
    (power (id G) n).app X = 𝟙 ((comonadPow G n).obj X) := by
  induction n generalizing X with
  | zero => exact power_zero_app (id G) X
  | succ n ih =>
      simp only [power_succ_app, ih, id_app, (comonadPow G n).map_id, Category.comp_id]

end FunctorSquare

namespace BarFunctorSquare

/-- The source is the actual functor-applied augmented bar. -/
abbrev source (F : C ⥤ D) (G : Comonad C) (M : C) : SimplicialObject.Augmented D :=
  (SimplicialObject.Augmented.whiskeringObj C D F).obj (resolutionAugmented G M)

/-- The degree map of the native power square, at the actual bar terms. -/
def levelHom (s : FunctorSquare G H F) (M : C) (n : ℕ) :
    (source F G M).left.obj (op ⦋n⦌) ⟶ (resolutionAugmented H (F.obj M)).left.obj (op ⦋n⦌) := by
  change F.obj ((comonadPow G (n + 1)).obj M) ⟶
    (comonadPow H (n + 1)).obj (F.obj M)
  exact (FunctorSquare.power s (n + 1)).app M

/-- The specified degree map retains the actual power-square component. -/
@[simp]
theorem levelHom_eq (s : FunctorSquare G H F) (M : C) (n : ℕ) :
    levelHom s M n = (FunctorSquare.power s (n + 1)).app M := rfl

private theorem bar_face (J : Comonad C) (M : C) {n : ℕ} (i : Fin (n + 2)) :
    (resolutionAugmented J M).left.δ i = cobarEpsilonAtPos J (n + 1) i M := by
  change (resolutionBar J M).map (SimplexCategory.δ i).op = _
  exact resolutionBar_map_δ_op J M i

private theorem bar_degeneracy (J : Comonad C) (M : C) {n : ℕ} (i : Fin (n + 1)) :
    (resolutionAugmented J M).left.σ i = cobarDeltaAtPos J (n + 1) i M := by
  change (resolutionBar J M).map (SimplexCategory.σ i).op = _
  exact resolutionBar_map_σ_op J M i

/-- The actual degree maps commute with every standard bar face. -/
theorem levelHom_face (s : FunctorSquare G H F) (M : C) {n : ℕ} (i : Fin (n + 2)) :
    levelHom s M (n + 1) ≫ (resolutionAugmented H (F.obj M)).left.δ i =
      (source F G M).left.δ i ≫ levelHom s M n := by
  have hH := bar_face H (F.obj M) i
  have hG : (source F G M).left.δ i = F.map (cobarEpsilonAtPos G (n + 1) i M) :=
    (SimplicialObject.Augmented.whiskeringObj_obj_left_δ F (resolutionAugmented G M) i).trans
      (congrArg F.map (bar_face G M i))
  calc
    _ = (FunctorSquare.power s (n + 2)).app M ≫ cobarEpsilonAtPos H (n + 1) i (F.obj M) :=
      (congrArg (fun f => f ≫ (resolutionAugmented H (F.obj M)).left.δ i)
        (levelHom_eq s M (n + 1))).trans
        (congrArg (fun f => (FunctorSquare.power s (n + 2)).app M ≫ f) hH)
    _ = F.map (cobarEpsilonAtPos G (n + 1) i M) ≫ (FunctorSquare.power s (n + 1)).app M :=
      (FunctorSquare.power_cobarEpsilonAtPos s (n + 1) i M).symm
    _ = _ :=
      ((congrArg (fun f => (source F G M).left.δ i ≫ f) (levelHom_eq s M n)).trans
        (congrArg (fun f => f ≫ (FunctorSquare.power s (n + 1)).app M) hG)).symm

/-- The actual degree maps commute with every standard bar degeneracy. -/
theorem levelHom_degeneracy (s : FunctorSquare G H F) (M : C) {n : ℕ} (i : Fin (n + 1)) :
    levelHom s M n ≫ (resolutionAugmented H (F.obj M)).left.σ i =
      (source F G M).left.σ i ≫ levelHom s M (n + 1) := by
  have hH := bar_degeneracy H (F.obj M) i
  have hG : (source F G M).left.σ i = F.map (cobarDeltaAtPos G (n + 1) i M) :=
    (SimplicialObject.Augmented.whiskeringObj_obj_left_σ F (resolutionAugmented G M) i).trans
      (congrArg F.map (bar_degeneracy G M i))
  calc
    _ = (FunctorSquare.power s (n + 1)).app M ≫ cobarDeltaAtPos H (n + 1) i (F.obj M) :=
      (congrArg (fun f => f ≫ (resolutionAugmented H (F.obj M)).left.σ i)
        (levelHom_eq s M n)).trans
        (congrArg (fun f => (FunctorSquare.power s (n + 1)).app M ≫ f) hH)
    _ = F.map (cobarDeltaAtPos G (n + 1) i M) ≫ (FunctorSquare.power s (n + 2)).app M :=
      (FunctorSquare.power_cobarDeltaAtPos s (n + 1) i M).symm
    _ = _ :=
      ((congrArg (fun f => (source F G M).left.σ i ≫ f) (levelHom_eq s M (n + 1))).trans
        (congrArg (fun f => f ≫ (FunctorSquare.power s (n + 2)).app M) hG)).symm

/-- The existing degree-map constructor assembles the canonical simplicial comparison. -/
def simplicialHom (s : FunctorSquare G H F) (M : C) :
    (source F G M).left ⟶ (resolutionAugmented H (F.obj M)).left :=
  SimplicialObject.homOfComponents (levelHom s M)
    (fun {n} i => levelHom_face s M i) (fun {n} i => levelHom_degeneracy s M i)

/-- Every actual simplicial component is the specified power map. -/
@[simp]
theorem simplicialHom_app (s : FunctorSquare G H F) (M : C) (n : ℕ) :
    (simplicialHom s M).app (op ⦋n⦌) = (FunctorSquare.power s (n + 1)).app M := rfl

/-- A map to a constant simplicial object is determined by its degree-zero component. -/
theorem constHom_ext_zero {Y : SimplicialObject D} {Z : D}
    {a b : Y ⟶ (SimplicialObject.const D).obj Z}
    (h : a.app (op ⦋0⦌) = b.app (op ⦋0⦌)) : a = b := by
  apply NatTrans.ext
  funext q
  obtain ⟨q⟩ := q
  cases q with
  | mk n =>
      let v : op ⦋n⦌ ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ ⦋n⦌ (0 : Fin (n + 1))).op
      have ha : Y.map v ≫ a.app (op ⦋0⦌) = a.app (op ⦋n⦌) ≫ 𝟙 Z := a.naturality v
      have hb : Y.map v ≫ b.app (op ⦋0⦌) = b.app (op ⦋n⦌) ≫ 𝟙 Z := b.naturality v
      exact (Category.comp_id _).symm.trans
        (ha.symm.trans ((congrArg (fun f => Y.map v ≫ f) h).trans
          (hb.trans (Category.comp_id _))))

/-- Counit compatibility makes the actual simplicial comparison an augmented map. -/
def hom (s : FunctorSquare G H F) (M : C) :
    source F G M ⟶ resolutionAugmented H (F.obj M) where
  left := simplicialHom s M
  right := 𝟙 (F.obj M)
  w := by
    apply constHom_ext_zero
    change (simplicialHom s M).app (op ⦋0⦌) ≫
        (resolutionAugmented H (F.obj M)).hom.app (op ⦋0⦌) =
      (source F G M).hom.app (op ⦋0⦌) ≫ 𝟙 (F.obj M)
    have hL : (simplicialHom s M).app (op ⦋0⦌) = s.app M :=
      (simplicialHom_app s M 0).trans (FunctorSquare.power_one_app s M)
    have hH := resolutionAugmented_hom_zero H (F.obj M)
    have hF : (source F G M).hom.app (op ⦋0⦌) = F.map (G.ε.app M) :=
      (SimplicialObject.Augmented.whiskeringObj_obj_hom_app
        F (resolutionAugmented G M) (op ⦋0⦌)).trans
        (congrArg F.map (resolutionAugmented_hom_zero G M))
    exact (congrArg (fun f => f ≫ (resolutionAugmented H (F.obj M)).hom.app (op ⦋0⦌)) hL).trans
      ((congrArg (fun f => s.app M ≫ f) hH).trans
        ((s.counit M).trans (hF.symm.trans (Category.comp_id _).symm)))

/-- The augmented bar comparison keeps the actual power component in each degree. -/
@[simp]
theorem hom_left_app (s : FunctorSquare G H F) (M : C) (n : ℕ) :
    (hom s M).left.app (op ⦋n⦌) = (FunctorSquare.power s (n + 1)).app M := rfl

/-- The augmentation point is unchanged by the bar comparison. -/
@[simp]
theorem hom_right (s : FunctorSquare G H F) (M : C) : (hom s M).right = 𝟙 (F.obj M) := rfl

/-- The actual degree-zero bar map is the original functor-square component. -/
@[simp]
theorem hom_left_zero (s : FunctorSquare G H F) (M : C) :
    (hom s M).left.app (op ⦋0⦌) = s.app M :=
  (hom_left_app s M 0).trans (FunctorSquare.power_one_app s M)

/-- The actual degree-one map retains both square components. -/
theorem hom_left_one (s : FunctorSquare G H F) (M : C) :
    (hom s M).left.app (op ⦋1⦌) = s.app (G.obj M) ≫ H.map (s.app M) :=
  (hom_left_app s M 1).trans (FunctorSquare.power_two_app s M)

/-- The augmented-map square is the literal counit-compatible bar square. -/
@[reassoc]
theorem hom_augmentation (s : FunctorSquare G H F) (M : C) :
    (hom s M).left ≫ (resolutionAugmented H (F.obj M)).hom =
      (source F G M).hom ≫ (SimplicialObject.const D).map (𝟙 (F.obj M)) :=
  (hom s M).w

/-- The whole bar comparison is natural in every actual coefficient map. -/
@[reassoc]
theorem hom_naturality (s : FunctorSquare G H F) {M N : C} (f : M ⟶ N) :
    hom s M ≫ resolutionHom H (F.map f) =
      (SimplicialObject.Augmented.whiskeringObj C D F).map (resolutionHom G f) ≫ hom s N := by
  apply SimplicialObject.Augmented.hom_ext
  · apply NatTrans.ext
    funext q
    obtain ⟨q⟩ := q
    cases q with
    | mk n =>
        change (hom s M).left.app (op ⦋n⦌) ≫
            (resolutionHom H (F.map f)).left.app (op ⦋n⦌) =
          F.map ((resolutionHom G f).left.app (op ⦋n⦌)) ≫ (hom s N).left.app (op ⦋n⦌)
        rw [hom_left_app, hom_left_app, resolutionHom_left_app, resolutionHom_left_app]
        exact (FunctorSquare.power_naturality s (n + 1) f).symm
  · change 𝟙 (F.obj M) ≫ F.map f = F.map f ≫ 𝟙 (F.obj N)
    exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The bar comparison is a natural transformation of the actual augmented-bar functors. -/
def natTrans (s : FunctorSquare G H F) :
    resolutionAugmentedFunctor G ⋙ SimplicialObject.Augmented.whiskeringObj C D F ⟶
      F ⋙ resolutionAugmentedFunctor H where
  app M := hom s M
  naturality {M N} f := (hom_naturality s f).symm

/-- The identity square gives the native identity-whiskering comparison. -/
theorem hom_id (G : Comonad C) (M : C) :
    hom (FunctorSquare.id G) M =
      (SimplicialObject.Augmented.whiskeringObjIdIsoApp (resolutionAugmented G M)).hom := by
  apply SimplicialObject.Augmented.hom_ext
  · apply NatTrans.ext
    funext q
    obtain ⟨q⟩ := q
    cases q with
    | mk n =>
        change (hom (FunctorSquare.id G) M).left.app (op ⦋n⦌) = 𝟙 _
        exact (hom_left_app (FunctorSquare.id G) M n).trans
          (FunctorSquare.power_id_app G (n + 1) M)
  · rfl

/-- Native comonad changes are recovered through the identity-whiskering comparison. -/
theorem hom_ofHom {G H : Comonad C} (f : G ⟶ H) (M : C) :
    hom (FunctorSquare.ofHom f) M =
      (SimplicialObject.Augmented.whiskeringObjIdIsoApp (resolutionAugmented G M)).hom ≫
        resolutionChange f M := by
  apply SimplicialObject.Augmented.hom_ext
  · apply NatTrans.ext
    funext q
    obtain ⟨q⟩ := q
    cases q with
    | mk n =>
        change (hom (FunctorSquare.ofHom f) M).left.app (op ⦋n⦌) =
          𝟙 _ ≫ (resolutionChange f M).left.app (op ⦋n⦌)
        exact ((hom_left_app (FunctorSquare.ofHom f) M n).trans
          (FunctorSquare.power_ofHom_app f (n + 1) M)).trans (Category.id_comp _).symm
  · change 𝟙 M = 𝟙 M ≫ 𝟙 M
    exact (Category.id_comp _).symm

section Composition

variable {E : Type uE} [Category.{vE} E] {I : Comonad E} {K : D ⥤ E}

/-- Native augmented-whiskering composition intertwines the two actual bar-map paths. -/
theorem hom_comp (s : FunctorSquare G H F) (t : FunctorSquare H I K) (M : C) :
    hom (FunctorSquare.comp s t) M =
      (SimplicialObject.Augmented.whiskeringObjCompIsoApp F K (resolutionAugmented G M)).hom ≫
        (SimplicialObject.Augmented.whiskeringObj D E K).map (hom s M) ≫ hom t (F.obj M) := by
  apply SimplicialObject.Augmented.hom_ext
  · apply NatTrans.ext
    funext q
    obtain ⟨q⟩ := q
    cases q with
    | mk n =>
        change (hom (FunctorSquare.comp s t) M).left.app (op ⦋n⦌) =
          𝟙 _ ≫ K.map ((hom s M).left.app (op ⦋n⦌)) ≫ (hom t (F.obj M)).left.app (op ⦋n⦌)
        rw [Category.id_comp, hom_left_app, hom_left_app, hom_left_app]
        exact FunctorSquare.power_comp_app s t (n + 1) M
  · change 𝟙 (K.obj (F.obj M)) = 𝟙 _ ≫ K.map (𝟙 (F.obj M)) ≫ 𝟙 _
    rw [K.map_id, Category.id_comp, Category.id_comp]

end Composition

end BarFunctorSquare

end CategoryTheory.Comonad
