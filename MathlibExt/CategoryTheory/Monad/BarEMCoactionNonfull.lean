/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.BarEMCoactionRightExtraDegeneracy

/-!
# Sections and endomorphisms of the original evaluated algebra bar

A coaction of the free–forgetful comonad gives a literal augmented section. In every
simplicial degree, its component is obtained by successive right insertions. The
section after augmentation need not come from an algebra morphism under the bar map.
-/

public noncomputable section

open CategoryTheory Limits Opposite SimplicialObject.Augmented

namespace CategoryTheory.Monad

universe v u

variable {C : Type u} [Category.{v} C] {T : Monad C}

local notation "X[" Q "]" => (emEvaluatedAugmented (Comonad.Coalgebra.A Q))
local notation "E[" Q "]" => (emEvaluatedCoactionRightExtraDegeneracy Q)

private abbrev simplexInitial : IsInitial (op (SimplexCategory.mk 0)) :=
  SimplexCategory.isTerminalZero.op

private def coactionSectionLeft (Q : T.adj.toComonad.Coalgebra) :
    (SimplicialObject.const T.Algebra).obj X[Q].right ⟶ X[Q].left :=
  (SimplicialObject.const T.Algebra).map E[Q].s' ≫
    (coneOfDiagramInitial simplexInitial X[Q].left).π

private theorem coactionSectionLeft_app (Q : T.adj.toComonad.Coalgebra)
    (n : SimplexCategoryᵒᵖ) :
    (coactionSectionLeft Q).app n = E[Q].s' ≫ X[Q].left.map (simplexInitial.to n) := rfl

/-- The constant augmented object at the given algebra maps into its original evaluated
bar by the coaction and the native cone at the initial simplex. -/
def emEvaluatedCoactionSection (Q : T.adj.toComonad.Coalgebra) :
    (SimplicialObject.Augmented.const).obj Q.A ⟶ X[Q] where
  left := coactionSectionLeft Q
  right := 𝟙 Q.A
  w := by
    apply NatTrans.ext
    funext n
    let eps : X[Q].left.obj (op (SimplexCategory.mk 0)) ⟶ Q.A :=
      X[Q].hom.app (op (SimplexCategory.mk 0))
    let epsn : X[Q].left.obj n ⟶ Q.A := X[Q].hom.app n
    change (coactionSectionLeft Q).app n ≫ epsn = 𝟙 Q.A ≫ 𝟙 Q.A
    have h := X[Q].hom.naturality (simplexInitial.to n)
    change X[Q].left.map (simplexInitial.to n) ≫ epsn = eps ≫ 𝟙 Q.A at h
    exact (congrArg (· ≫ epsn) (coactionSectionLeft_app Q n)).trans
      ((Category.assoc _ _ _).trans ((congrArg (E[Q].s' ≫ ·) (h.trans (Category.comp_id eps))).trans
        (E[Q].s'_comp_ε.trans (Category.id_comp _).symm)))

/-- The degree-zero component of the actual augmented section is the given coaction. -/
theorem emEvaluatedCoactionSection_zero (Q : T.adj.toComonad.Coalgebra) :
    (emEvaluatedCoactionSection Q).left.app (op (SimplexCategory.mk 0)) = Q.a := by
  change (coactionSectionLeft Q).app (op (SimplexCategory.mk 0)) = _
  have h : simplexInitial.to (op (SimplexCategory.mk 0)) = 𝟙 _ := simplexInitial.hom_ext _ _
  rw [coactionSectionLeft_app, h, Functor.map_id, Category.comp_id,
    emEvaluatedCoactionRightExtraDegeneracy_s']

private theorem coaction_first_repeat (Q : T.adj.toComonad.Coalgebra) :
    Q.a ≫ E[Q].s 0 = Q.a ≫ X[Q].left.σ (0 : Fin 1) := by
  have hs : X[Q].left.σ (0 : Fin 1) = T.free.map (barEtaAtPos T 0 0 Q.A.A) := by
    change emEvalAlgebra.map ((emBar Q.A).map (SimplexCategory.σ (0 : Fin 1)).op) = _
    rw [emBar_map_σ_op]
    rfl
  rw [emEvaluatedCoactionRightExtraDegeneracy_s, hs]
  apply Algebra.Hom.ext
  change Q.a.f ≫ T.map Q.a.f = Q.a.f ≫ T.map (T.η.app Q.A.A)
  have h := congrArg Algebra.Hom.f Q.coassoc
  change Q.a.f ≫ T.map (T.η.app Q.A.A ≫ 𝟙 _) = Q.a.f ≫ T.map Q.a.f at h
  rw [Category.comp_id] at h
  exact h.symm

/-- Each successive component of the augmented section is obtained by the original
right extra insertion. This uses coassociativity at the first insertion and the
repeated-insertion law in all positive degrees. -/
theorem emEvaluatedCoactionSection_succ (Q : T.adj.toComonad.Coalgebra) (n : ℕ) :
    (emEvaluatedCoactionSection Q).left.app (op (SimplexCategory.mk (n + 1))) =
      (emEvaluatedCoactionSection Q).left.app (op (SimplexCategory.mk n)) ≫ E[Q].s n := by
  let s := (emEvaluatedCoactionSection Q).left
  let component (n : ℕ) : Q.A ⟶ X[Q].left.obj (op (SimplexCategory.mk n)) :=
    s.app (op (SimplexCategory.mk n))
  have hs (n : ℕ) : component (n + 1) = component n ≫ X[Q].left.σ (Fin.last n) := by
    have h := s.naturality (SimplexCategory.σ (Fin.last n)).op
    change 𝟙 Q.A ≫ component (n + 1) = component n ≫ X[Q].left.σ (Fin.last n) at h
    exact (Category.id_comp _).symm.trans h
  change component (n + 1) = component n ≫ E[Q].s n
  induction n with
  | zero =>
      have h : component 0 = Q.a := emEvaluatedCoactionSection_zero Q
      rw [hs, h]
      exact (coaction_first_repeat Q).symm
  | succ n ih =>
      calc
        component (n + 1 + 1) = component (n + 1) ≫ X[Q].left.σ (Fin.last (n + 1)) := hs _
        _ = component (n + 1) ≫ E[Q].s (n + 1) := by
          rw [ih, Category.assoc, Category.assoc, emEvaluatedCoactionRightExtraDegeneracy_repeat]

private def emEvaluatedToConstant (A : T.Algebra) :
    emEvaluatedAugmented A ⟶ (SimplicialObject.Augmented.const).obj A where
  left := (emEvaluatedAugmented A).hom
  right := 𝟙 A
  w := by
    apply NatTrans.ext
    funext n
    change (emEvaluatedAugmented A).hom.app n ≫ 𝟙 A =
      (emEvaluatedAugmented A).hom.app n ≫ 𝟙 A
    rfl

/-- Augmentation followed by the coaction section is an actual augmented bar endomorphism
whose augmentation-target map is the identity. -/
def emEvaluatedCoactionEndo (Q : T.adj.toComonad.Coalgebra) : X[Q] ⟶ X[Q] :=
  emEvaluatedToConstant Q.A ≫ emEvaluatedCoactionSection Q

/-- If the degree-zero augmentation is not monic, the section-after-augmentation
endomorphism is not the point evaluation of `emHom` of any algebra endomorphism. -/
theorem emEvaluatedCoactionEndo_not_emHom (Q : T.adj.toComonad.Coalgebra)
    (proper : ¬ Mono (X[Q].hom.app (op (SimplexCategory.mk 0)))) (f : Q.A ⟶ Q.A) :
    emEvaluatedCoactionEndo Q ≠
      (SimplicialObject.Augmented.whiskeringObj _ _ emEvalAlgebra).map (emHom f) := by
  intro he
  have hb := congrArg (fun m : X[Q] ⟶ X[Q] ↦ m.right) he
  change 𝟙 Q.A ≫ 𝟙 Q.A = emEvalAlgebra.map (emHom f).right at hb
  rw [Category.id_comp, emHom_right] at hb
  have hf : f = 𝟙 Q.A := hb.symm
  subst f
  rw [emHom_id, Functor.map_id] at he
  have hn := congrArg (fun m : X[Q] ⟶ X[Q] ↦ m.left.app (op (SimplexCategory.mk 0))) he
  change X[Q].hom.app (op (SimplexCategory.mk 0)) ≫
    (emEvaluatedCoactionSection Q).left.app (op (SimplexCategory.mk 0)) = 𝟙 _ at hn
  rw [emEvaluatedCoactionSection_zero] at hn
  apply proper
  let eps : X[Q].left.obj (op (SimplexCategory.mk 0)) ⟶ Q.A :=
    X[Q].hom.app (op (SimplexCategory.mk 0))
  change Mono eps
  let sec : Q.A ⟶ X[Q].left.obj (op (SimplexCategory.mk 0)) := Q.a
  have hz : eps ≫ sec = 𝟙 _ := hn
  exact mono_of_mono_fac hz

end CategoryTheory.Monad
