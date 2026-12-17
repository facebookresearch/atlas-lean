/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.IntegerProductTail
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
meta import Lean.Elab.Tactic.Omega
meta import Mathlib.Tactic.Abel

/-!
# The actual Roos inverse of arbitrary integer-family product tails

At original factor `p + N + m`, the inverse row is the finite sum of
product coordinates at offsets `N` through `N + m`. The literal
identity-minus-zero-prepending difference has both round trips by finite
telescoping. Only Preadditive structure and countable products are used.
The maps are natural in both starting cutoffs and arbitrary coefficient maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite
open scoped BigOperators

universe u v

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]
    (A : ℤ → C) (p : ℤ)

/-- The ORIGINAL chosen product tails form the inverse zero-prepending tower. -/
def integerProductTailTower : ℕᵒᵖ ⥤ C where
  obj i := integerProductTail A (p + (i.unop : ℤ))
  map {i j} f := integerProductTailMap A (p + (j.unop : ℤ)) (p + (i.unop : ℤ))
    (by have h := leOfHom f.unop; omega)
  map_id i := integerProductTailMap_self A (p + (i.unop : ℤ))
  map_comp {i j k} f g := by
    have hij := leOfHom f.unop
    have hjk := leOfHom g.unop
    exact (integerProductTailMap_comp A (p + (k.unop : ℤ)) (p + (j.unop : ℤ))
      (p + (i.unop : ℤ)) (by omega) (by omega)).symm

local notation "T" => integerProductTailTower A p
local notation "P" => sequentialProduct T
local notation:max "cut" N:max => p + (N : ℤ)
local notation:max "π" N:max =>
  Pi.π (fun k : ℕ => Functor.obj (integerProductTailTower A p) (op k)) N
local notation:max "μ" N:max s:max => integerProductTailCoordinate A (cut N) s
local notation:max "z" N:max s:max => (π N) ≫ (μ N s)
local notation "D" => sequentialDifference T

/-- The finite ORIGINAL factor sums construct each inverse row in its chosen product. -/
def integerProductTailRoosInverseRow (N : ℕ) : P ⟶ (T).obj (op N) :=
  Pi.lift (fun m => ∑ l ∈ Finset.range (m + 1), z (N + l) (cut N + (m : ℤ)))

/-- The ORIGINAL product of these constructed rows is the actual Roos inverse. -/
def integerProductTailRoosInverse : P ⟶ P :=
  Pi.lift (integerProductTailRoosInverseRow A p)

local notation:max "U" N:max =>
  @id (P ⟶ integerProductTail A (cut N)) (integerProductTailRoosInverseRow A p N)
local notation "I" => integerProductTailRoosInverse A p

/-- Each constructed row retains its ORIGINAL finite-factor sum. -/
@[reassoc]
theorem integerProductTailRoosInverseRow_coordinate (N m : ℕ) :
    U N ≫ μ N (cut N + (m : ℤ)) =
      ∑ l ∈ Finset.range (m + 1), z (N + l) (cut N + (m : ℤ)) := by
  erw [integerProductTailCoordinate_nat, integerProductTailRoosInverseRow,
    Pi.lift_comp_π]

/-- Every product-inverse coordinate is the same original finite sum. -/
@[reassoc]
theorem integerProductTailRoosInverse_coordinate (N m : ℕ) :
    I ≫ π N ≫ μ N (cut N + (m : ℤ)) =
      ∑ l ∈ Finset.range (m + 1), z (N + l) (cut N + (m : ℤ)) := by
  erw [← Category.assoc, integerProductTailRoosInverse, Pi.lift_comp_π,
    integerProductTailRoosInverseRow_coordinate]

/-- The ORIGINAL Roos difference retains its subtraction sign at every integer factor. -/
@[reassoc]
theorem integerProductTailDifference_coordinate (N : ℕ) (s : ℤ) :
    D ≫ π N ≫ μ N s = z N s - z (N + 1) s := by
  erw [← Category.assoc, sequentialDifference_π, Preadditive.sub_comp, Category.assoc]
  change z N s - π (N + 1) ≫
    integerProductTailMap A (cut N) (cut (N + 1)) (by omega) ≫ μ N s = _
  dsimp only [integerProductTailTower]
  rw [integerProductTailMap_coordinate]

private lemma integerTailCellSum_head {V : Type*} [AddCommGroup V] (f : ℕ → V) (m : ℕ) :
    (∑ l ∈ Finset.range (m + 1), f l) = f 0 + ∑ l ∈ Finset.range m, f (l + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      abel

private lemma integerTailCellSum_difference {V : Type*} [AddCommGroup V] (f : ℕ → V) (m : ℕ) :
    (∑ l ∈ Finset.range (m + 1), (f l - f (l + 1))) = f 0 - f (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      abel

/-- The constructed inverse rows satisfy the ORIGINAL zero-prepending transition equation. -/
theorem integerProductTailRoosInverseRow_transition (N : ℕ) :
    U N - U (N + 1) ≫ integerProductTailMap A (cut N) (cut (N + 1)) (by omega) = π N := by
  apply integerProductTail_hom_ext
  intro s
  by_cases hs : s < cut N
  · rw [integerProductTailCoordinate_below A (cut N) s hs]
    exact CategoryTheory.Limits.comp_zero.trans CategoryTheory.Limits.comp_zero.symm
  · obtain ⟨m, rfl⟩ := Int.le.dest (le_of_not_gt hs)
    erw [Preadditive.sub_comp, Category.assoc, integerProductTailMap_coordinate]
    cases m with
    | zero =>
        rw [integerProductTailCoordinate_below A (cut (N + 1)) _ (by omega),
          comp_zero, sub_zero]
        have hrow := integerProductTailRoosInverseRow_coordinate A p N 0
        rw [Finset.sum_range_one] at hrow
        exact hrow.trans (congrArg
          (fun k : ℕ => z k (cut N + ((0 : ℕ) : ℤ))) (Nat.add_zero N))
    | succ m =>
        have hcell : cut (N + 1) + (m : ℤ) = cut N + ((m + 1 : ℕ) : ℤ) := by omega
        have hnext := integerProductTailRoosInverseRow_coordinate A p (N + 1) m
        erw [hcell] at hnext
        have hrow := integerProductTailRoosInverseRow_coordinate A p N (m + 1)
        rw [integerTailCellSum_head] at hrow
        have hidx : ∀ l : ℕ, N + (l + 1) = (N + 1) + l := by intro l; omega
        have hsum : (∑ l ∈ Finset.range (m + 1),
            z (N + (l + 1)) (cut N + ((m + 1 : ℕ) : ℤ))) =
            ∑ l ∈ Finset.range (m + 1),
              z ((N + 1) + l) (cut N + ((m + 1 : ℕ) : ℤ)) := by
          apply Finset.sum_congr rfl
          intro l hl
          exact congrArg (fun k : ℕ => z k (cut N + ((m + 1 : ℕ) : ℤ))) (hidx l)
        have hhead : z (N + 0) (cut N + ((m + 1 : ℕ) : ℤ)) =
            z N (cut N + ((m + 1 : ℕ) : ℤ)) :=
          congrArg (fun k : ℕ => z k (cut N + ((m + 1 : ℕ) : ℤ))) (Nat.add_zero N)
        have htail : (∑ l ∈ Finset.range (m + 1),
            z (N + (l + 1)) (cut N + ((m + 1 : ℕ) : ℤ))) =
            U (N + 1) ≫ μ (N + 1) (cut N + ((m + 1 : ℕ) : ℤ)) := by
          calc
            _ = ∑ l ∈ Finset.range (m + 1),
                z ((N + 1) + l) (cut N + ((m + 1 : ℕ) : ℤ)) := by
              simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] using hsum
            _ = _ := hnext.symm
        have hrow' : U N ≫ μ N (cut N + ((m + 1 : ℕ) : ℤ)) =
            z N (cut N + ((m + 1 : ℕ) : ℤ)) +
              U (N + 1) ≫ μ (N + 1) (cut N + ((m + 1 : ℕ) : ℤ)) :=
          hrow.trans (congrArg₂
            (fun f g : P ⟶ A (cut N + ((m + 1 : ℕ) : ℤ)) => f + g) hhead htail)
        exact sub_eq_iff_eq_add.mpr hrow'

/-- The finite inverse followed by the ORIGINAL difference is the identity. -/
theorem integerProductTailRoosInverse_difference : I ≫ D = 𝟙 P := by
  apply Pi.hom_ext
  intro N
  simp only [integerProductTailRoosInverse, Category.assoc, sequentialDifference_π,
    Preadditive.comp_sub, Pi.lift_comp_π, Pi.lift_comp_π_assoc, Category.id_comp]
  exact integerProductTailRoosInverseRow_transition A p N

/-- The ORIGINAL difference followed by the finite inverse is the identity. -/
theorem integerProductTailDifference_inverse : D ≫ I = 𝟙 P := by
  apply Pi.hom_ext
  intro N
  apply integerProductTail_hom_ext
  intro s
  by_cases hs : s < cut N
  · rw [integerProductTailCoordinate_below A (cut N) s hs]
    exact CategoryTheory.Limits.comp_zero.trans
      CategoryTheory.Limits.comp_zero.symm
  · obtain ⟨m, rfl⟩ := Int.le.dest (le_of_not_gt hs)
    erw [Category.id_comp, Category.assoc, Category.assoc]
    erw [integerProductTailRoosInverse_coordinate, Preadditive.comp_sum]
    have hdiff :
        (∑ j ∈ Finset.range (m + 1), D ≫ z (N + j) (cut N + (m : ℤ))) =
          ∑ j ∈ Finset.range (m + 1),
            (z (N + j) (cut N + (m : ℤ)) - z (N + j + 1) (cut N + (m : ℤ))) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact integerProductTailDifference_coordinate A p (N + j) _
    have htel : (∑ j ∈ Finset.range (m + 1),
        (z (N + j) (cut N + (m : ℤ)) - z (N + j + 1) (cut N + (m : ℤ)))) =
          z N (cut N + (m : ℤ)) := by
      calc
        _ = ∑ j ∈ Finset.range (m + 1),
            (z (N + j) (cut N + (m : ℤ)) -
              z (N + (j + 1)) (cut N + (m : ℤ))) := by
          apply Finset.sum_congr rfl
          intro j hj
          exact congrArg (fun t : P ⟶ A (cut N + (m : ℤ)) =>
            z (N + j) (cut N + (m : ℤ)) - t)
              (congrArg (fun k : ℕ => z k (cut N + (m : ℤ))) (Nat.add_assoc N j 1))
        _ = z (N + 0) (cut N + (m : ℤ)) -
            z (N + (m + 1)) (cut N + (m : ℤ)) :=
          integerTailCellSum_difference (fun l => z (N + l) (cut N + (m : ℤ))) m
        _ = z (N + 0) (cut N + (m : ℤ)) := by
          rw [sub_eq_self]
          erw [integerProductTailCoordinate_below A (cut (N + (m + 1))) _ (by omega),
            comp_zero]
        _ = z N (cut N + (m : ℤ)) :=
          congrArg (fun k : ℕ => z k (cut N + (m : ℤ))) (Nat.add_zero N)
    exact hdiff.trans htel

/-- The ORIGINAL arbitrary-family Roos difference is the actual finite-cell Iso. -/
def integerProductTailDifferenceIso : P ≅ P where
  hom := D
  inv := I
  hom_inv_id := integerProductTailDifference_inverse A p
  inv_hom_id := integerProductTailRoosInverse_difference A p

/-- ORIGINAL changes of starting cutoff give the actual zero-prepending tower map. -/
def integerProductTailTowerMap (q : ℤ) (hpq : p ≤ q) : integerProductTailTower A q ⟶ T where
  app i := integerProductTailMap A (p + (i.unop : ℤ)) (q + (i.unop : ℤ)) (by omega)
  naturality i j f := by
    have hij := leOfHom f.unop
    have h₁ := integerProductTailMap_comp A (p + (j.unop : ℤ)) (q + (j.unop : ℤ))
      (q + (i.unop : ℤ)) (by omega) (by omega)
    have h₂ := integerProductTailMap_comp A (p + (j.unop : ℤ)) (p + (i.unop : ℤ))
      (q + (i.unop : ℤ)) (by omega) (by omega)
    exact h₁.trans h₂.symm

/-- The finite inverse intertwines the ORIGINAL changes of starting cutoff. -/
theorem integerProductTailRoosInverse_cutoff_naturality (q : ℤ) (hpq : p ≤ q) :
    integerProductTailRoosInverse A q ≫
        sequentialProductMap (integerProductTailTowerMap A p q hpq) =
      sequentialProductMap (integerProductTailTowerMap A p q hpq) ≫ I := by
  apply (cancel_mono (integerProductTailDifferenceIso A p).hom).1
  change (integerProductTailRoosInverse A q ≫
      sequentialProductMap (integerProductTailTowerMap A p q hpq)) ≫ sequentialDifference T =
    (sequentialProductMap (integerProductTailTowerMap A p q hpq) ≫ I) ≫ sequentialDifference T
  rw [Category.assoc, sequentialDifference_naturality, ← Category.assoc,
    integerProductTailRoosInverse_difference, Category.id_comp, Category.assoc,
    integerProductTailRoosInverse_difference, Category.comp_id]

variable {A} {B : ℤ → C} (α : ∀ s, A s ⟶ B s)

/-- Arbitrary coefficient maps form their actual ORIGINAL integer-tail tower map. -/
def integerProductTailTowerCoefficientMap : T ⟶ integerProductTailTower B p where
  app i := integerProductTailCoefficientMap α (p + (i.unop : ℤ))
  naturality i j f := by
    have hij := leOfHom f.unop
    exact (integerProductTailCoefficientMap_naturality α
      (p + (j.unop : ℤ)) (p + (i.unop : ℤ)) (by omega)).symm

/-- The finite inverse is natural in arbitrary ORIGINAL family coefficients. -/
theorem integerProductTailRoosInverse_coefficient_naturality :
    I ≫ sequentialProductMap (integerProductTailTowerCoefficientMap p α) =
      sequentialProductMap (integerProductTailTowerCoefficientMap p α) ≫
        integerProductTailRoosInverse B p := by
  apply (cancel_mono (integerProductTailDifferenceIso B p).hom).1
  change (I ≫ sequentialProductMap (integerProductTailTowerCoefficientMap p α)) ≫
      sequentialDifference (integerProductTailTower B p) =
    (sequentialProductMap (integerProductTailTowerCoefficientMap p α) ≫
      integerProductTailRoosInverse B p) ≫ sequentialDifference (integerProductTailTower B p)
  rw [Category.assoc, sequentialDifference_naturality, ← Category.assoc,
    integerProductTailRoosInverse_difference, Category.id_comp, Category.assoc,
    integerProductTailRoosInverse_difference, Category.comp_id]

end CategoryTheory.Limits
