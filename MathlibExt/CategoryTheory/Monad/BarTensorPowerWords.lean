/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.BarDegeneracyWord
public import MathlibExt.CategoryTheory.Monad.MonoidalBar
public import MathlibExt.CategoryTheory.Monoidal.Unbiased.OrderedTensor

/-!
# Tensor-power computation of every original bar degeneracy word

The original left-associated ordered powers are compared with the actual
tensor-monad powers by the original associators and unitors. The comparison
carries a literal insertion of the monoid unit to `etaAtPos`; the public
bar positions are obtained using the existing `Fin.rev` convention.
Consequently every full degeneracy word gives the original bar map.

All comparisons are natural in the complete input functor. No symmetry,
unit cofibrancy, latching cofibration or weak-equivalence assumption is used.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

universe u₁ u₂ u₃ v₁ v₂ v₃

open CategoryTheory CategoryTheory.MonoidalCategory Opposite
open scoped CategoryTheory.MonObj Simplicial

namespace CategoryTheory.Monad.BarTensorPowerWords

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D]
variable {E : Type u₃} [Category.{v₃} E]

open BarDegeneracyWord

/-- The original ordered power, retaining the original unit in degree zero. -/
abbrev power (M : C) (n : ℕ) : C := OrderedTensor.obj (fun _ : Fin n => M)

/-- Associators group the actual ordered power onto its last coefficient.
Degree zero is the original left unitor. -/
def powerActionIso (M : C) [MonObj M] : (n : ℕ) → (X : C) →
    power M n ⊗ X ≅ (monadPow (tensorMonad M) n).obj X
  | 0, X => λ_ X
  | n + 1, X => (α_ (power M n) M X) ≪≫ powerActionIso M n (M ⊗ X)

/-- The original arbitrary coefficient map commutes with the actual grouping. -/
@[reassoc]
theorem powerActionIso_naturality (M : C) [MonObj M] (n : ℕ)
    {X Y : C} (f : X ⟶ Y) :
    (power M n ◁ f) ≫ (powerActionIso M n Y).hom =
      (powerActionIso M n X).hom ≫ (monadPow (tensorMonad M) n).map f := by
  induction n generalizing X Y with
  | zero => exact leftUnitor_naturality f
  | succ n ih =>
      change ((power M n ⊗ M) ◁ f) ≫
          ((α_ (power M n) M Y).hom ≫ (powerActionIso M n (M ⊗ Y)).hom) =
        ((α_ (power M n) M X).hom ≫ (powerActionIso M n (M ⊗ X)).hom) ≫
          (monadPow (tensorMonad M) n).map (M ◁ f)
      rw [← Category.assoc, associator_naturality_right, Category.assoc,
        ih, ← Category.assoc]

/-- The same grouping is a full functor isomorphism on arbitrary coefficients. -/
def powerActionFunctorIso (M : C) [MonObj M] (n : ℕ) :
    tensorLeft (power M n) ≅ monadPow (tensorMonad M) n :=
  NatIso.ofComponents (powerActionIso M n) (fun f => powerActionIso_naturality M n f)

/-- Insert the actual monoid unit after the last retained coefficient. -/
def lastInsertion (M : C) [MonObj M] (P : C) : P ⟶ P ⊗ M :=
  (ρ_ P).inv ≫ (P ◁ η[M])

/-- The complete tensor square for a last insertion follows from the original
middle associator naturality and the triangle law. -/
theorem lastInsertion_tensor (M : C) [MonObj M] (P X : C) :
    (lastInsertion M P ▷ X) ≫ (α_ P M X).hom =
      P ◁ (tensorMonad M).η.app X := by
  change (((ρ_ P).inv ≫ (P ◁ η[M])) ▷ X) ≫ (α_ P M X).hom =
    P ◁ ((λ_ X).inv ≫ (η[M] ▷ X))
  rw [comp_whiskerRight, Category.assoc, associator_naturality_middle,
    ← Category.assoc, triangle_assoc_comp_right_inv, whiskerLeft_comp]

/-- Insert the actual unit at a raw left-counted position. Position zero is
the final tensor letter; successors retain that final letter and recurse. -/
def insertion (M : C) [MonObj M] : {n : ℕ} → (i : Fin (n + 1)) →
    (power M n ⟶ power M (n + 1))
  | 0, _ => lastInsertion M (power M 0)
  | n + 1, ⟨0, _⟩ => lastInsertion M (power M (n + 1))
  | n + 1, ⟨k + 1, hk⟩ => insertion M ⟨k, by omega⟩ ▷ M

/-- Raw position zero always inserts at the original last letter. -/
theorem insertion_zero (M : C) [MonObj M] (n : ℕ) :
    insertion M (0 : Fin (n + 1)) = lastInsertion M (power M n) := by
  cases n <;> rfl

/-- Raw successor positions retain the actual last monoid coefficient. -/
theorem insertion_succ (M : C) [MonObj M] (n : ℕ) (i : Fin (n + 1)) :
    insertion M (i.succ : Fin (n + 2)) = insertion M i ▷ M := by
  cases i
  rfl

omit [MonoidalCategory C] in
private theorem etaAtPos_zero (T : Monad C) (n : ℕ) (X : C) :
    etaAtPos T n (0 : Fin (n + 1)) X = (monadPow T n).map (T.η.app X) := by
  cases n <;> rfl

omit [MonoidalCategory C] in
private theorem etaAtPos_succ (T : Monad C) (n : ℕ) (i : Fin (n + 1)) (X : C) :
    etaAtPos T (n + 1) i.succ X = etaAtPos T n i (T.obj X) := by
  cases i
  rfl

private theorem insertion_zero_intertwines (M : C) [MonObj M] (n : ℕ) (X : C) :
    (insertion M (0 : Fin (n + 1)) ▷ X) ≫ (powerActionIso M (n + 1) X).hom =
      (powerActionIso M n X).hom ≫ etaAtPos (tensorMonad M) n 0 X := by
  rw [insertion_zero]
  change (lastInsertion M (power M n) ▷ X) ≫
      ((α_ (power M n) M X).hom ≫ (powerActionIso M n (M ⊗ X)).hom) = _
  rw [← Category.assoc, lastInsertion_tensor, etaAtPos_zero]
  exact powerActionIso_naturality M n ((tensorMonad M).η.app X)

/-- Every actual tensor-unit insertion is the original raw monad insertion,
under the full ordered grouping comparison. -/
@[reassoc]
theorem insertion_intertwines (M : C) [MonObj M] {n : ℕ}
    (i : Fin (n + 1)) (X : C) :
    (insertion M i ▷ X) ≫ (powerActionIso M (n + 1) X).hom =
      (powerActionIso M n X).hom ≫ etaAtPos (tensorMonad M) n i X := by
  induction n generalizing X with
  | zero =>
      have hi : (i : Fin 1) = 0 := Fin.eq_zero i
      subst i
      exact insertion_zero_intertwines M 0 X
  | succ n ih =>
      refine Fin.cases (insertion_zero_intertwines M (n + 1) X) (fun j => ?_) i
      rw [insertion_succ]
      change (insertion M j ▷ M ▷ X) ≫
          ((α_ (power M (n + 1)) M X).hom ≫
            (powerActionIso M (n + 1) (M ⊗ X)).hom) =
        ((α_ (power M n) M X).hom ≫ (powerActionIso M n (M ⊗ X)).hom) ≫
          etaAtPos (tensorMonad M) (n + 1) j.succ X
      rw [← Category.assoc, associator_naturality_left, Category.assoc,
        ih j (M ⊗ X), ← Category.assoc, etaAtPos_succ]
      let f : power M (n + 1) ⊗ X ⟶ (monadPow (tensorMonad M) n).obj (M ⊗ X) :=
        (α_ (power M n) M X).hom ≫ (powerActionIso M n (M ⊗ X)).hom
      change f ≫ etaAtPos (tensorMonad M) n j (M ⊗ X) =
        f ≫ etaAtPos (tensorMonad M) n j (M ⊗ X)
      rfl

/-- Public simplex positions retain the exact existing `Fin.rev` convention. -/
@[reassoc]
theorem insertion_bar_intertwines (M : C) [MonObj M] {n : ℕ}
    (i : Fin (n + 1)) (X : C) :
    (insertion M i.rev ▷ X) ≫ (powerActionIso M (n + 1) X).hom =
      (powerActionIso M n X).hom ≫ barEtaAtPos (tensorMonad M) n i X :=
  insertion_intertwines M i.rev X

/-- Tensor the actual unit insertions of the complete original simplex word. -/
def powerWordMap (M : C) [MonObj M] : {n k : ℕ} →
    SimplexCategory.EpiDegeneracyWord n k → (power M k ⟶ power M n)
  | _, _, .nil n => 𝟙 (power M n)
  | _, _, .cons i tail => powerWordMap M tail ≫ insertion M i.rev

/-- Every complete unit word agrees with the actual tensor-monad word,
including degree zero and every original inserted position. -/
@[reassoc]
theorem powerWordMap_intertwines (M : C) [MonObj M] {n k : ℕ}
    (w : SimplexCategory.EpiDegeneracyWord n k) (X : C) :
    (powerWordMap M w ▷ X) ≫ (powerActionIso M n X).hom =
      (powerActionIso M k X).hom ≫ powerMap (tensorMonad M) w X := by
  induction w with
  | nil n =>
      change ((𝟙 (power M n)) ▷ X) ≫ _ = _ ≫ 𝟙 _
      rw [id_whiskerRight, Category.id_comp, Category.comp_id]
  | cons i tail ih =>
      change ((powerWordMap M tail ≫ insertion M i.rev) ▷ X) ≫
          (powerActionIso M _ X).hom =
        (powerActionIso M _ X).hom ≫
          (powerMap (tensorMonad M) tail X ≫ barEtaAtPos (tensorMonad M) _ i X)
      rw [comp_whiskerRight, Category.assoc, insertion_bar_intertwines,
        ← Category.assoc, ih, Category.assoc]

/-- Retain the complete original left coefficient functor and right module
functor while displaying the actual ordered tensor powers. -/
abbrev powerBarObj (M : C) [MonObj M] (R : RightModule (tensorMonad M) D)
    (L : LeftModule E (tensorMonad M)) (n : ℕ) : E ⥤ D :=
  (L.functor ⋙ tensorLeft (power M n)) ⋙ R.functor

/-- The complete original bar object comparison is natural in every input. -/
def carrierIso (M : C) [MonObj M] (R : RightModule (tensorMonad M) D)
    (L : LeftModule E (tensorMonad M)) (n : ℕ) :
    powerBarObj M R L n ≅ barObj (tensorMonad M) R L n :=
  NatIso.ofComponents
    (fun a => R.functor.mapIso (powerActionIso M n (L.functor.obj a))) (by
      intro a b f
      change R.functor.map (power M n ◁ L.functor.map f) ≫
          R.functor.map (powerActionIso M n (L.functor.obj b)).hom =
        R.functor.map (powerActionIso M n (L.functor.obj a)).hom ≫
          R.functor.map ((monadPow (tensorMonad M) n).map (L.functor.map f))
      rw [← Functor.map_comp, ← Functor.map_comp, powerActionIso_naturality])

/-- The original unit-word tensor map, retaining all input-functor morphisms. -/
def wordTransformation (M : C) [MonObj M] (R : RightModule (tensorMonad M) D)
    (L : LeftModule E (tensorMonad M)) {n k : ℕ}
    (w : SimplexCategory.EpiDegeneracyWord n k) : powerBarObj M R L k ⟶ powerBarObj M R L n where
  app a := R.functor.map (powerWordMap M w ▷ L.functor.obj a)
  naturality a b f := by
    change R.functor.map (power M k ◁ L.functor.map f) ≫
        R.functor.map (powerWordMap M w ▷ L.functor.obj b) =
      R.functor.map (powerWordMap M w ▷ L.functor.obj a) ≫
        R.functor.map (power M n ◁ L.functor.map f)
    rw [← Functor.map_comp, ← Functor.map_comp, whisker_exchange]

/-- The full tensor-word map is the genuine original bar map under the
constructed carrier comparison, with every original unit and position retained. -/
theorem wordTransformation_bar (M : C) [MonObj M] (R : RightModule (tensorMonad M) D)
    (L : LeftModule E (tensorMonad M)) {n k : ℕ}
    (w : SimplexCategory.EpiDegeneracyWord n k) :
    wordTransformation M R L w ≫ (carrierIso M R L n).hom =
      (carrierIso M R L k).hom ≫ (twoSidedBar (tensorMonad M) R L).map w.toSimplex.op := by
  ext a
  change R.functor.map (powerWordMap M w ▷ L.functor.obj a) ≫
      R.functor.map (powerActionIso M n (L.functor.obj a)).hom =
    R.functor.map (powerActionIso M k (L.functor.obj a)).hom ≫
      ((twoSidedBar (tensorMonad M) R L).map w.toSimplex.op).app a
  rw [bar_map_word_app]
  let X : C := L.functor.obj a
  let f : power M k ⊗ X ⟶ (monadPow (tensorMonad M) k).obj X :=
    (powerActionIso M k X).hom
  let g : (monadPow (tensorMonad M) k).obj X ⟶ (monadPow (tensorMonad M) n).obj X :=
    powerMap (tensorMonad M) w X
  let h : power M k ⊗ X ⟶ (monadPow (tensorMonad M) n).obj X :=
    (powerWordMap M w ▷ X) ≫ (powerActionIso M n X).hom
  change R.functor.map (powerWordMap M w ▷ X) ≫
      R.functor.map (powerActionIso M n X).hom = R.functor.map f ≫ R.functor.map g
  calc
    _ = R.functor.map h := (R.functor.map_comp _ _).symm
    _ = R.functor.map (f ≫ g) := R.functor.congr_map (powerWordMap_intertwines M w X)
    _ = R.functor.map f ≫ R.functor.map g := R.functor.map_comp f g

end CategoryTheory.Monad.BarTensorPowerWords
