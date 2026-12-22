/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Module
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.Data.Fin.VecNotation

/-!
# Natural alternating bilinear forms on internal modules

A natural alternating family on generalized points is determined by its value on the
projections of the binary Cartesian power of the module carrier. The representing arrow
is characterized by separate linearity on generalized points and vanishing on the diagonal.
-/

public noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj RingObj CommRingObj ModuleObj

namespace CategoryTheory.ModuleObjCat

universe u v

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [CommRingObj R]

/-- A degree-two alternating form at every stage, with evaluation natural under precomposition
of generalized vectors. The scalars and vector module at a stage are the native hom types. -/
structure NaturalAlternatingBilinearForm (M : ModuleObjCat R) where
  /-- The alternating form at a stage. -/
  app (T : C) : (T ⟶ M.X) [⋀^Fin 2]→ₗ[(T ⟶ R)] (T ⟶ R)
  /-- Precomposition of the value agrees with precomposition in both slots. -/
  naturality {T U : C} (q : U ⟶ T) (x : Fin 2 → (T ⟶ M.X)) :
    q ≫ app T x = app U (fun i ↦ q ≫ x i)

/-- Evaluation of an arrow on Cartesian pairs of generalized vectors is additive and
scalar-linear in each slot and vanishes on the diagonal at every stage. -/
structure IsAlternatingBilinearArrow (M : ModuleObjCat R) (h : M.X ⊗ M.X ⟶ R) : Prop where
  /-- Additivity in the first slot. -/
  add_left {T : C} (x x' y : T ⟶ M.X) :
    lift (x + x') y ≫ h = (lift x y ≫ h) + (lift x' y ≫ h)
  /-- Additivity in the second slot. -/
  add_right {T : C} (x y y' : T ⟶ M.X) :
    lift x (y + y') ≫ h = (lift x y ≫ h) + (lift x y' ≫ h)
  /-- Scalar linearity in the first slot. -/
  smul_left {T : C} (r : T ⟶ R) (x y : T ⟶ M.X) :
    lift (r • x) y ≫ h = r • (lift x y ≫ h)
  /-- Scalar linearity in the second slot. -/
  smul_right {T : C} (r : T ⟶ R) (x y : T ⟶ M.X) :
    lift x (r • y) ≫ h = r • (lift x y ≫ h)
  /-- Evaluation at two equal vectors vanishes. -/
  diagonal {T : C} (x : T ⟶ M.X) : lift x x ≫ h = 0

private theorem fin_two (i : Fin 2) : i = 0 ∨ i = 1 := by omega

private theorem tuple_eta {A : Type*} (x : Fin 2 → A) : ![x 0, x 1] = x := by
  funext i
  rcases fin_two i with rfl | rfl <;> rfl

private theorem update_first {A : Type*} [DecidableEq (Fin 2)] (x : Fin 2 → A) (y : A) :
    Function.update x 0 y = ![y, x 1] := by
  funext i
  rcases fin_two i with rfl | rfl
  · exact Function.update_self _ _ _
  · exact Function.update_of_ne (by omega : (1 : Fin 2) ≠ 0) _ _

private theorem update_second {A : Type*} [DecidableEq (Fin 2)] (x : Fin 2 → A) (y : A) :
    Function.update x 1 y = ![x 0, y] := by
  funext i
  rcases fin_two i with rfl | rfl
  · exact Function.update_of_ne (by omega : (0 : Fin 2) ≠ 1) _ _
  · exact Function.update_self _ _ _

variable {M : ModuleObjCat R}

private theorem eval_projections (a : NaturalAlternatingBilinearForm M) {T : C}
    (x y : T ⟶ M.X) :
    lift x y ≫ a.app (M.X ⊗ M.X) ![fst M.X M.X, snd M.X M.X] = a.app T ![x, y] := by
  rw [a.naturality]
  apply congrArg (a.app T)
  funext i
  rcases fin_two i with rfl | rfl
  · exact lift_fst _ _
  · exact lift_snd _ _

private def onStage (h : M.X ⊗ M.X ⟶ R) (law : IsAlternatingBilinearArrow M h) (T : C) :
    (T ⟶ M.X) [⋀^Fin 2]→ₗ[(T ⟶ R)] (T ⟶ R) where
  toFun x := lift (x 0) (x 1) ≫ h
  map_update_add' := by
    intro _ x i u u'
    rcases fin_two i with rfl | rfl
    · simp only [update_first]
      exact law.add_left u u' (x 1)
    · simp only [update_second]
      exact law.add_right (x 0) u u'
  map_update_smul' := by
    intro _ x i r u
    rcases fin_two i with rfl | rfl
    · simp only [update_first]
      exact law.smul_left r u (x 1)
    · simp only [update_second]
      exact law.smul_right r (x 0) u
  map_eq_zero_of_eq' x i j eq ne := by
    rcases fin_two i with rfl | rfl <;> rcases fin_two j with rfl | rfl
    · exact (ne rfl).elim
    · change lift (x 0) (x 1) ≫ h = 0
      rw [← eq]
      exact law.diagonal _
    · change lift (x 0) (x 1) ≫ h = 0
      rw [eq]
      exact law.diagonal _
    · exact (ne rfl).elim

private theorem form_ext (a b : NaturalAlternatingBilinearForm M)
    (he : ∀ T x, a.app T x = b.app T x) : a = b := by
  have h : a.app = b.app := by
    funext T
    exact AlternatingMap.ext (he T)
  cases a
  cases b
  cases h
  rfl

/-- Natural alternating bilinear forms are equivalent to arrows from the native binary carrier
power whose pair evaluations are separately linear and vanish on the diagonal. The forward map
evaluates at the two projections; the inverse evaluates by pairing at each stage. -/
def naturalAlternatingBilinearFormEquiv (M : ModuleObjCat R) :
    NaturalAlternatingBilinearForm M ≃ {h : M.X ⊗ M.X ⟶ R // IsAlternatingBilinearArrow M h} where
  toFun a := ⟨a.app (M.X ⊗ M.X) ![fst M.X M.X, snd M.X M.X], by
    constructor
    · intro T x x' y
      simp only [eval_projections]
      have eq := (a.app T).map_update_add ![x, y] 0 x x'
      rw [update_first, update_first, update_first] at eq
      exact eq
    · intro T x y y'
      simp only [eval_projections]
      have eq := (a.app T).map_update_add ![x, y] 1 y y'
      rw [update_second, update_second, update_second] at eq
      exact eq
    · intro T r x y
      simp only [eval_projections]
      have eq := (a.app T).map_update_smul ![x, y] 0 r x
      rw [update_first, update_first] at eq
      exact eq
    · intro T r x y
      simp only [eval_projections]
      have eq := (a.app T).map_update_smul ![x, y] 1 r y
      rw [update_second, update_second] at eq
      exact eq
    · intro T x
      rw [eval_projections]
      exact (a.app T).map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl (by decide)⟩
  invFun h :=
    { app := onStage h.val h.property
      naturality := by
        intro T U q x
        change q ≫ (lift (x 0) (x 1) ≫ h.val) = lift (q ≫ x 0) (q ≫ x 1) ≫ h.val
        rw [← Category.assoc, comp_lift] }
  left_inv a := by
    apply form_ext
    intro T x
    change lift (x 0) (x 1) ≫ a.app (M.X ⊗ M.X) ![fst M.X M.X, snd M.X M.X] = a.app T x
    rw [eval_projections, tuple_eta]
  right_inv h := by
    apply Subtype.ext
    change lift (fst M.X M.X) (snd M.X M.X) ≫ h.val = h.val
    rw [lift_fst_snd, Category.id_comp]

end CategoryTheory.ModuleObjCat
