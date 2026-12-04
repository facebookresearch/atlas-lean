/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplexCategory.EpiDegeneracyWord
public import MathlibExt.CategoryTheory.Monad.BarSimplicial

/-!
# Full degeneracy-word computation for the original monadic bar

The map of every ordinal epi in the genuine two-sided bar is computed as
the composite of the original monad unit insertions. Each position uses
`barEtaAtPos`, hence the original `Fin.rev` convention. The computation
holds as a complete natural transformation and is natural in arbitrary
maps of the input carrier. It requires no monoidal or model structure.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Opposite
open scoped Simplicial

namespace CategoryTheory.Monad.BarDegeneracyWord

universe u₁ u₂ u₃ v₁ v₂ v₃

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {A : Type u₃} [Category.{v₃} A]

open SimplexCategory.EpiDegeneracyWord

/-- Insert the original units in the original word positions, in the
opposite order appropriate to a simplicial object. -/
def powerMap (T : Monad C) : {n k : ℕ} → SimplexCategory.EpiDegeneracyWord n k →
    (X : C) → ((monadPow T k).obj X ⟶ (monadPow T n).obj X)
  | _, _, .nil n, X => 𝟙 ((monadPow T n).obj X)
  | _, _, .cons (n := n) i tail, X =>
      powerMap T tail X ≫ barEtaAtPos T n i X

/-- Every original input map commutes with the whole word of unit insertions. -/
@[reassoc]
theorem powerMap_naturality (T : Monad C) {n k : ℕ}
    (w : SimplexCategory.EpiDegeneracyWord n k) {X Y : C} (f : X ⟶ Y) :
    (monadPow T k).map f ≫ powerMap T w Y =
      powerMap T w X ≫ (monadPow T n).map f := by
  induction w with
  | nil n => exact (Category.comp_id _).trans (Category.id_comp _).symm
  | cons i tail ih =>
      change (monadPow T _).map f ≫ (powerMap T tail Y ≫ barEtaAtPos T _ i Y) =
        (powerMap T tail X ≫ barEtaAtPos T _ i X) ≫ (monadPow T _).map f
      rw [← Category.assoc, ih, Category.assoc, barEtaAtPos_naturality, ← Category.assoc]

/-- The whole unit word, as a natural transformation between the actual powers. -/
def powerTransformation (T : Monad C) {n k : ℕ}
    (w : SimplexCategory.EpiDegeneracyWord n k) : monadPow T k ⟶ monadPow T n where
  app := powerMap T w
  naturality _ _ f := powerMap_naturality T w f

/-- Word concatenation inserts the same original units in simplicial order. -/
theorem powerMap_comp (T : Monad C) {n k l : ℕ}
    (w : SimplexCategory.EpiDegeneracyWord n k)
    (v : SimplexCategory.EpiDegeneracyWord k l) (X : C) :
    powerMap T (w.comp v) X = powerMap T v X ≫ powerMap T w X := by
  induction w with
  | nil n => exact (Category.comp_id _).symm
  | cons i tail ih =>
      change powerMap T (tail.comp v) X ≫ barEtaAtPos T _ i X =
        powerMap T v X ≫ (powerMap T tail X ≫ barEtaAtPos T _ i X)
      rw [ih, Category.assoc]

/-- The full map of a represented epi word in the original bar, at every input. -/
theorem bar_map_word_app (T : Monad C) (R : RightModule T D) (L : LeftModule A T)
    {n k : ℕ} (w : SimplexCategory.EpiDegeneracyWord n k) (a : A) :
    ((twoSidedBar T R L).map w.toSimplex.op).app a =
      R.functor.map (powerMap T w (L.functor.obj a)) := by
  induction w with
  | nil n =>
      change ((twoSidedBar T R L).map (𝟙 (op ⦋n⦌))).app a = R.functor.map (𝟙 _)
      rw [Functor.map_id, NatTrans.id_app, Functor.map_id]
      let X : C := L.functor.obj a
      change (𝟙 (R.functor.obj ((monadPow T n).obj X))) =
        (𝟙 (R.functor.obj ((monadPow T n).obj X)))
      rfl
  | @cons n k i tail ih =>
      change ((twoSidedBar T R L).map
        (tail.toSimplex.op ≫ (SimplexCategory.σ i).op)).app a =
          R.functor.map (powerMap T tail (L.functor.obj a) ≫
            barEtaAtPos T _ i (L.functor.obj a))
      rw [Functor.map_comp, NatTrans.comp_app, ih, twoSidedBar_map_σ_op_app,
        Functor.map_comp]
      let X : C := L.functor.obj a
      let f : (monadPow T k).obj X ⟶ (monadPow T n).obj X := powerMap T tail X
      let g : (monadPow T n).obj X ⟶ (monadPow T (n + 1)).obj X := barEtaAtPos T n i X
      change R.functor.map f ≫ R.functor.map g = R.functor.map f ≫ R.functor.map g
      rfl

/-- The full natural transformation computed by the word, preserving both
original bar coefficients and every arbitrary map in the input category. -/
def barTransformation (T : Monad C) (R : RightModule T D) (L : LeftModule A T)
    {n k : ℕ} (w : SimplexCategory.EpiDegeneracyWord n k) :
    barObj T R L k ⟶ barObj T R L n where
  app a := R.functor.map (powerMap T w (L.functor.obj a))
  naturality a b f := by
    change R.functor.map ((monadPow T k).map (L.functor.map f)) ≫
        R.functor.map (powerMap T w (L.functor.obj b)) =
      R.functor.map (powerMap T w (L.functor.obj a)) ≫
        R.functor.map ((monadPow T n).map (L.functor.map f))
    rw [← Functor.map_comp, ← Functor.map_comp, powerMap_naturality]

/-- Equality of complete bar maps, not merely equality of their carriers. -/
theorem bar_map_word (T : Monad C) (R : RightModule T D) (L : LeftModule A T)
    {n k : ℕ} (w : SimplexCategory.EpiDegeneracyWord n k) :
    (twoSidedBar T R L).map w.toSimplex.op = barTransformation T R L w := by
  ext a
  exact bar_map_word_app T R L w a

/-- The unit-word formula computes the supplied ordinal epi itself. -/
theorem bar_map_epi_app (T : Monad C) (R : RightModule T D) (L : LeftModule A T)
    {n k : ℕ} (θ : ⦋n⦌ ⟶ ⦋k⦌) [Epi θ] (a : A) :
    ((twoSidedBar T R L).map θ.op).app a =
      R.functor.map (powerMap T (ofEpi θ) (L.functor.obj a)) := by
  have h := bar_map_word_app T R L (ofEpi θ) a
  rw [toSimplex_ofEpi] at h
  exact h

/-- Different valid words for the same original epi give the same full bar
transformation; no coherence assumption on the selected word is needed. -/
theorem barTransformation_eq_of_toSimplex_eq
    (T : Monad C) (R : RightModule T D) (L : LeftModule A T)
    {n k : ℕ} (w v : SimplexCategory.EpiDegeneracyWord n k)
    (h : w.toSimplex = v.toSimplex) :
    barTransformation T R L w = barTransformation T R L v := by
  rw [← bar_map_word, ← bar_map_word, h]

/-- Composition retains the exact ordinal epi maps and the original bar maps. -/
theorem barTransformation_comp (T : Monad C) (R : RightModule T D)
    (L : LeftModule A T) {n k l : ℕ}
    (w : SimplexCategory.EpiDegeneracyWord n k)
    (v : SimplexCategory.EpiDegeneracyWord k l) :
    barTransformation T R L (w.comp v) =
      barTransformation T R L v ≫ barTransformation T R L w := by
  ext a
  change R.functor.map (powerMap T (w.comp v) (L.functor.obj a)) =
    R.functor.map (powerMap T v (L.functor.obj a)) ≫
      R.functor.map (powerMap T w (L.functor.obj a))
  rw [powerMap_comp, Functor.map_comp]

end CategoryTheory.Monad.BarDegeneracyWord
