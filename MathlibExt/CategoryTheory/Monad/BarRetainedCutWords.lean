/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.BarDegeneracyWord
public import MathlibExt.AlgebraicTopology.SimplexCategory.RezkSharpDegeneracyCuts

/-!
# Original retained-cut maps as words of actual bar units

The quotient of every original retained-cut set is genuinely epi. Its
chosen degeneracy word therefore computes the original bar map as the
composite of the original units in the original reversed positions.
The full transformation retains both coefficients and every input map.
An actual ordinal triangle gives the entire cut-diagram triangle, so
the existing native cut-factor triangle can be used without replacing
its maps or assuming a diagram comparison isomorphism.

This is ordinary bar-map computation. It asserts no latching cofibration,
Reedy cofibrancy, weak augmentation or realization equivalence.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Opposite
open scoped Simplicial

namespace CategoryTheory.Monad.BarRetainedCutWords

universe u₁ u₂ u₃ v₁ v₂ v₃

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {A : Type u₃} [Category.{v₃} A]

open SimplexCategory.RezkSharpDegeneracy SimplexCategory.EpiDegeneracyWord
open BarDegeneracyWord

/-- A word representing the exact original retained-cut quotient. -/
def cutWord {n : ℕ} (S : Finset (Fin n)) :
    SimplexCategory.EpiDegeneracyWord n S.card := by
  let _ : Epi (cutQuotient S) := cutQuotient_epi S
  exact ofEpi (cutQuotient S)

/-- Every selected word represents the original quotient, with the same degrees. -/
theorem cutWord_toSimplex {n : ℕ} (S : Finset (Fin n)) :
    (cutWord S).toSimplex = cutQuotient S := by
  let _ : Epi (cutQuotient S) := cutQuotient_epi S
  exact toSimplex_ofEpi (cutQuotient S)

/-- The original cut leg, computed by the full word of original unit insertions. -/
def cutMap (T : Monad C) (R : RightModule T D) (L : LeftModule A T)
    {n : ℕ} (S : Finset (Fin n)) : barObj T R L S.card ⟶ barObj T R L n :=
  barTransformation T R L (cutWord S)

/-- The unit-word construction is the actual original bar quotient map. -/
theorem cutMap_eq (T : Monad C) (R : RightModule T D) (L : LeftModule A T)
    {n : ℕ} (S : Finset (Fin n)) :
    cutMap T R L S = (twoSidedBar T R L).map (cutQuotient S).op := by
  change barTransformation T R L (cutWord S) = _
  rw [← bar_map_word, cutWord_toSimplex]

/-- Complete carrier computation at every original input and every cut set. -/
theorem cutMap_app (T : Monad C) (R : RightModule T D) (L : LeftModule A T)
    {n : ℕ} (S : Finset (Fin n)) (a : A) :
    (cutMap T R L S).app a =
      R.functor.map (powerMap T (cutWord S) (L.functor.obj a)) := rfl

/-- Arbitrary original input maps commute with the original cut leg. -/
@[reassoc]
theorem cutMap_input_naturality (T : Monad C) (R : RightModule T D)
    (L : LeftModule A T) {n : ℕ} (S : Finset (Fin n)) {a b : A} (f : a ⟶ b) :
    R.functor.map ((monadPow T S.card).map (L.functor.map f)) ≫
        (cutMap T R L S).app b =
      (cutMap T R L S).app a ≫
        R.functor.map ((monadPow T n).map (L.functor.map f)) :=
  (cutMap T R L S).naturality f

/-- The exact original ordinal triangle gives the full bar cut-diagram
triangle. The morphism `β` is retained on both sides of the computation. -/
theorem cutMap_triangle (T : Monad C) (R : RightModule T D) (L : LeftModule A T)
    {n : ℕ} (S U : Finset (Fin n)) (β : ⦋U.card⦌ ⟶ ⦋S.card⦌)
    (hβ : cutQuotient U ≫ β = cutQuotient S) :
    (twoSidedBar T R L).map β.op ≫ cutMap T R L U = cutMap T R L S := by
  let B : SimplicialObject (A ⥤ D) := twoSidedBar T R L
  rw [cutMap_eq, cutMap_eq]
  change B.map β.op ≫ B.map (cutQuotient U).op = B.map (cutQuotient S).op
  calc
    B.map β.op ≫ B.map (cutQuotient U).op =
        B.map (β.op ≫ (cutQuotient U).op) := (B.map_comp _ _).symm
    _ = B.map (cutQuotient S).op := by
      change B.map ((cutQuotient U ≫ β).op) = B.map (cutQuotient S).op
      rw [hβ]

/-- Every actual ordinal factor in the original cut triangle is genuinely epi. -/
theorem cutFactor_epi {n : ℕ} (S U : Finset (Fin n)) (β : ⦋U.card⦌ ⟶ ⦋S.card⦌)
    (hβ : cutQuotient U ≫ β = cutQuotient S) : Epi β := by
  let _ : Epi (cutQuotient S) := cutQuotient_epi S
  let _ : Epi (cutQuotient U ≫ β) := by rw [hβ]; infer_instance
  exact epi_of_epi (cutQuotient U) β

/-- The full factor-map computation uses the exact `β` from the original
triangle and its actual unit word, not just the quotient maps' carriers. -/
theorem cutFactor_bar_map_app
    (T : Monad C) (R : RightModule T D) (L : LeftModule A T)
    {n : ℕ} (S U : Finset (Fin n)) (β : ⦋U.card⦌ ⟶ ⦋S.card⦌)
    (hβ : cutQuotient U ≫ β = cutQuotient S) (a : A) :
    let _ : Epi β := cutFactor_epi S U β hβ
    ((twoSidedBar T R L).map β.op).app a =
      R.functor.map (powerMap T (ofEpi β) (L.functor.obj a)) := by
  let _ : Epi β := cutFactor_epi S U β hβ
  exact bar_map_epi_app T R L β a

/-- Degree zero retains the genuine identity cut leg and original coefficients. -/
theorem cutMap_zero (T : Monad C) (R : RightModule T D) (L : LeftModule A T) :
    cutMap T R L (∅ : Finset (Fin 0)) = 𝟙 (barObj T R L 0) := by
  let B : SimplicialObject (A ⥤ D) := twoSidedBar T R L
  let q : ⦋0⦌ ⟶ ⦋0⦌ := cutQuotient (n := 0) (∅ : Finset (Fin 0))
  have hqEpi : Epi q := cutQuotient_epi (n := 0) (∅ : Finset (Fin 0))
  have hq : q = 𝟙 ⦋0⦌ := @SimplexCategory.eq_id_of_epi ⦋0⦌ q hqEpi
  rw [cutMap_eq]
  change B.map q.op = 𝟙 (B.obj (op ⦋0⦌))
  rw [hq]
  exact B.map_id _

end CategoryTheory.Monad.BarRetainedCutWords
