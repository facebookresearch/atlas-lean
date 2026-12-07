/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.CyclicConnesChainMaps
import Mathlib.Tactic

/-!
# The actual cyclic-Connes chain homotopy equivalence

The alternating-side homotopy uses the original unit insertion on odd columns.
The regular-side homotopy uses its cube and removes the actual square correction.
This proves homotopy equivalence without assuming square-zero contraction,
ground flatness, or an isomorphism of model outputs.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory HomologicalComplex HomologicalComplex₂

universe u v

namespace ModuleCat.Algebra.Hochschild.CyclicConnes

variable (k : Type u) [CommRing k] (A : Type v) [Ring A] [Algebra k A]
local notation "c" => ComplexShape.down ℕ

/-- The actual square correction in an original regular cell. -/
def squareCorrectionOriginal (p n j : ℕ) (h : 2 * p + n = j) :
    NonUnital.chainLevel k A A n ⟶ (regularTotal k A).X j :=
  match p with
  | 0 => 0
  | r + 1 => N k A n ≫ s k A n ≫ s k A (n + 1) ≫
      a k A (n + 2) ≫ connesι k A r (n + 2) j (by omega)

/-- The regular-side composite has its literal square correction. -/
@[reassoc]
theorem connesι_composite (p n j : ℕ) (h : 2 * p + n = j) :
    connesι k A p n j h ≫ inclusionF k A j ≫ projectionF k A j =
      connesι k A p n j h + squareCorrectionOriginal k A p n j h := by
  rw [connesι_inclusion_assoc]
  cases p with
  | zero =>
      simp only [inclusionOriginal, squareCorrectionOriginal, add_zero, zero_mul]
      rw [cyclicι_projection, projectionCell_even]
  | succ p =>
      simp only [inclusionOriginal, Preadditive.add_comp, Category.assoc]
      rw [cyclicι_projection, projectionCell_even, cyclicι_projection, projectionCell_odd]
      rfl

/-- The even-column alternating composite has exactly its native sN correction. -/
@[reassoc]
theorem cyclicι_composite_even (p n j : ℕ) (h : 2 * p + n = j) :
    cyclicι k A (2 * p) n j h ≫ projectionF k A j ≫ inclusionF k A j =
      inclusionOriginal k A p n j h := by
  rw [cyclicι_projection_assoc, projectionCell_even, connesι_inclusion]

/-- The odd-column composite has no further correction because aN is zero. -/
@[reassoc]
theorem cyclicι_composite_odd (p n j : ℕ) (h : (2 * p + 1) + n = j) :
    cyclicι k A (2 * p + 1) n j h ≫ projectionF k A j ≫ inclusionF k A j =
      s k A n ≫ a k A (n + 1) ≫ cyclicι k A (2 * p) (n + 1) j (by omega) := by
  rw [cyclicι_projection_assoc, projectionCell_odd, Category.assoc, connesι_inclusion]
  cases p <;> simp only [inclusionOriginal, Preadditive.comp_add,
    Category.assoc, a_N_assoc, zero_comp, comp_zero, add_zero]

/-- The alternating operator family is supported on the actual backward relation. -/
def alternatingHomotopyFamily (i j : ℕ) (h : c.Rel j i) :
    (alternatingTotal k A).X i ⟶ (alternatingTotal k A).X j :=
  alternatingHomotopyF k A i ≫
    ((alternatingTotal k A).XIsoOfEq (show i + 1 = j from h)).hom

/-- The regular cube operator family uses the same actual relation. -/
def regularHomotopyFamily (i j : ℕ) (h : c.Rel j i) :
    (regularTotal k A).X i ⟶ (regularTotal k A).X j :=
  regularHomotopyF k A i ≫ ((regularTotal k A).XIsoOfEq (show i + 1 = j from h)).hom

/-- The alternating operator boundary is exactly the comparison composite minus identity. -/
theorem alternating_nullMap :
    Homotopy.nullHomotopicMap' (alternatingHomotopyFamily k A) =
      projection k A ≫ inclusion k A - 𝟙 (alternatingTotal k A) := by
  apply HomologicalComplex.Hom.ext
  funext j
  cases j with
  | zero =>
      rw [Homotopy.nullHomotopicMap'_f_of_not_rel_left (k₁ := 1) (k₀ := 0)
        (by rfl) (by intro l; simp [ComplexShape.down_Rel])]
      apply total.hom_ext
      intro p q hpq
      have hp : p = 0 := by omega
      have hq : q = 0 := by omega
      subst p
      subst q
      simp only [alternatingHomotopyFamily, HomologicalComplex.XIsoOfEq_rfl,
        Iso.refl_hom, Category.comp_id, HomologicalComplex.comp_f,
        HomologicalComplex.sub_f, HomologicalComplex.id_f, Preadditive.comp_sub]
      rw [cyclicι_alternatingHomotopy_assoc, cyclicι_composite_even]
      simp only [inclusionOriginal, dif_neg (by decide : ¬ 0 % 2 = 1),
        zero_comp, add_zero, Category.comp_id, sub_self]
  | succ j =>
      rw [Homotopy.nullHomotopicMap'_f (k₂ := j + 2) (k₁ := j + 1) (k₀ := j)
        (by rfl) (by rfl)]
      simp only [alternatingHomotopyFamily, HomologicalComplex.XIsoOfEq_rfl,
        Iso.refl_hom, Category.comp_id]
      apply total.hom_ext
      intro p q hpq
      have hpar : ∃ r, p = 2 * r ∨ p = 2 * r + 1 := ⟨p / 2, by omega⟩
      rcases hpar with ⟨r, hp | hp⟩
      · subst p
        cases r with
        | zero =>
            have hq : q = j + 1 := by omega
            subst q
            rw [Preadditive.comp_add, cyclicι_d_zero_column k A j (j + 1) j rfl rfl,
              Category.assoc, cyclicι_alternatingHomotopy,
              cyclicι_alternatingHomotopy_assoc]
            simp only [dif_neg (by decide : ¬ 0 % 2 = 1), comp_zero, zero_comp,
              HomologicalComplex.sub_f, HomologicalComplex.comp_f,
              HomologicalComplex.id_f, Preadditive.comp_sub,
              cyclicι_composite_even, inclusionOriginal, add_zero, Category.comp_id, sub_self]
        | succ r =>
            cases q with
            | zero =>
                rw [Preadditive.comp_add,
                  cyclicι_d_zero_degree k A (2 * r + 1) (j + 1) j (by omega) (by omega),
                  Category.assoc, cyclicι_alternatingHomotopy,
                  cyclicι_alternatingHomotopy_assoc]
            | succ n =>
                rw [Preadditive.comp_add,
                  cyclicι_d k A (2 * r + 1) n (j + 1) j (by omega) (by omega),
                  Preadditive.add_comp, Category.assoc, cyclicι_alternatingHomotopy,
                  Category.assoc, cyclicι_alternatingHomotopy,
                  cyclicι_alternatingHomotopy_assoc]
            all_goals
              have ho : ¬ Even (2 * r + 1) := by omega
              simp only [if_neg ho, HomologicalComplex.sub_f, HomologicalComplex.comp_f,
                HomologicalComplex.id_f, Preadditive.comp_sub,
                cyclicι_composite_even, inclusionOriginal, Category.assoc]
              simp only [dif_pos (by omega : (2 * r + 1) % 2 = 1),
                dif_neg (by omega : ¬ (2 * (r + 1)) % 2 = 1),
                zero_comp, comp_zero, add_zero, zero_add, Category.comp_id]
              abel
      · subst p
        cases q with
        | zero =>
            rw [Preadditive.comp_add,
              cyclicι_d_zero_degree k A (2 * r) (j + 1) j (by omega) (by omega),
              Category.assoc, cyclicι_alternatingHomotopy,
              cyclicι_alternatingHomotopy_assoc,
              cyclicι_d k A (2 * r) 0 (j + 2) (j + 1) (by omega) (by omega)]
            have he : Even (2 * r) := ⟨r, by omega⟩
            have ho : ¬ Even (2 * r + 1) := by omega
            simp only [if_pos he, dif_pos (by omega : (2 * r + 1) % 2 = 1),
              dif_neg (by omega : ¬ (2 * r) % 2 = 1), comp_zero, zero_add,
              Preadditive.comp_add, Preadditive.comp_neg, NonUnital.signedVertical_eq,
              if_neg ho, Category.assoc]
            rw [← Category.assoc, (contraction k A).contraction_zero]
        | succ n =>
            rw [Preadditive.comp_add,
              cyclicι_d k A (2 * r) n (j + 1) j (by omega) (by omega),
              Preadditive.add_comp, Category.assoc, cyclicι_alternatingHomotopy,
              Category.assoc, cyclicι_alternatingHomotopy,
              cyclicι_alternatingHomotopy_assoc,
              cyclicι_d k A (2 * r) (n + 1) (j + 2) (j + 1) (by omega) (by omega)]
            have he : Even (2 * r) := ⟨r, by omega⟩
            have ho : ¬ Even (2 * r + 1) := by omega
            simp only [if_pos he, dif_pos (by omega : (2 * r + 1) % 2 = 1),
              dif_neg (by omega : ¬ (2 * r) % 2 = 1), comp_zero,
              Preadditive.comp_add, Preadditive.comp_neg, Preadditive.neg_comp,
              NonUnital.signedVertical_eq, if_neg ho, Category.assoc]
            rw [← Preadditive.add_comp, ← Preadditive.comp_add,
              (contraction k A).contraction_succ]
        all_goals
          simp only [HomologicalComplex.sub_f, HomologicalComplex.comp_f,
            HomologicalComplex.id_f, Preadditive.comp_sub,
            cyclicι_composite_odd, Category.comp_id, Category.id_comp]
          abel

/-- The regular cube boundary is the actual regular-side square correction. -/
theorem regular_nullMap :
    Homotopy.nullHomotopicMap' (regularHomotopyFamily k A) =
      inclusion k A ≫ projection k A - 𝟙 (regularTotal k A) := by
  apply HomologicalComplex.Hom.ext
  funext j
  cases j with
  | zero =>
      rw [Homotopy.nullHomotopicMap'_f_of_not_rel_left (k₁ := 1) (k₀ := 0)
        (by rfl) (by intro l; simp [ComplexShape.down_Rel])]
      apply connes_hom_ext k A
      intro p n hpn
      have hp : p = 0 := by omega
      have hn : n = 0 := by omega
      subst p
      subst n
      simp only [regularHomotopyFamily, HomologicalComplex.XIsoOfEq_rfl,
        Iso.refl_hom, Category.comp_id, HomologicalComplex.sub_f,
        HomologicalComplex.comp_f, HomologicalComplex.id_f, Preadditive.comp_sub]
      rw [connesι_regularHomotopy_assoc, connesι_composite]
      simp only [regularHomotopyOriginal, squareCorrectionOriginal,
        zero_comp, add_zero, Category.comp_id, sub_self]
  | succ j =>
      rw [Homotopy.nullHomotopicMap'_f (k₂ := j + 2) (k₁ := j + 1) (k₀ := j)
        (by rfl) (by rfl)]
      simp only [regularHomotopyFamily, HomologicalComplex.XIsoOfEq_rfl,
        Iso.refl_hom, Category.comp_id]
      apply connes_hom_ext k A
      intro p n hpn
      cases p with
      | zero =>
          have hn : n = j + 1 := by omega
          subst n
          rw [Preadditive.comp_add, connesι_d_zero_column k A j (j + 1) j rfl rfl,
            Category.assoc, connesι_regularHomotopy, connesι_regularHomotopy_assoc]
          simp only [regularHomotopyOriginal, zero_comp, comp_zero, add_zero,
            HomologicalComplex.sub_f, HomologicalComplex.comp_f,
            HomologicalComplex.id_f, Preadditive.comp_sub,
            connesι_composite, squareCorrectionOriginal, Category.comp_id, sub_self]
      | succ p =>
          cases n with
          | zero =>
              rw [Preadditive.comp_add,
                connesι_d_zero_degree k A p (j + 1) j (by omega) (by omega),
                Category.assoc, connesι_regularHomotopy, connesι_regularHomotopy_assoc]
              cases p <;>
                simp only [regularHomotopyOriginal, B_eq, a_N_assoc,
                  zero_comp, comp_zero, add_zero, Category.assoc]
              all_goals
                first
                | rw [connesι_d_zero_column k A 2 (j + 2) (j + 1) (by omega) (by omega)]
                | rw [connesι_d k A _ 2 (j + 2) (j + 1) (by omega) (by omega)]
                simp only [Preadditive.comp_add, B_eq, a_N_assoc, zero_comp,
                  comp_zero, add_zero, Category.assoc]
                rw [a_d, ← Category.assoc, (contraction k A).contraction_cube_zero]
          | succ n =>
              rw [Preadditive.comp_add,
                connesι_d k A p n (j + 1) j (by omega) (by omega),
                Preadditive.add_comp, Category.assoc, connesι_regularHomotopy,
                Category.assoc, connesι_regularHomotopy, connesι_regularHomotopy_assoc]
              cases p <;>
                simp only [regularHomotopyOriginal, B_eq, a_N_assoc,
                  zero_comp, comp_zero, add_zero, Category.assoc]
              all_goals
                first
                | rw [connesι_d_zero_column k A (n + 3) (j + 2) (j + 1)
                    (by omega) (by omega)]
                | rw [connesι_d k A _ (n + 3) (j + 2) (j + 1) (by omega) (by omega)]
                simp only [Preadditive.comp_add, B_eq, a_N_assoc, zero_comp,
                  comp_zero, add_zero, Category.assoc]
                rw [a_d, N_d, ← Preadditive.comp_add, ← Preadditive.add_comp,
                  (contraction k A).contraction_cube_succ]
          all_goals
            simp only [HomologicalComplex.sub_f, HomologicalComplex.comp_f,
              HomologicalComplex.id_f, Preadditive.comp_sub, connesι_composite,
              squareCorrectionOriginal, Category.comp_id, Category.assoc]
            abel

/-- A native operator-family boundary supplies the actual comparison homotopy. -/
private def homotopyOfDifference {K : ChainComplex (ModuleCat.{max u v} k) ℕ}
    (f g : K ⟶ K) (H : ∀ i j, c.Rel j i → (K.X i ⟶ K.X j))
    (hH : Homotopy.nullHomotopicMap' H = f - g) : Homotopy f g := by
  have he : f = g + Homotopy.nullHomotopicMap' H := by rw [hH]; abel
  exact (Homotopy.ofEq he).trans
    (((Homotopy.refl g).add (Homotopy.nullHomotopy' H)).trans (Homotopy.ofEq (add_zero g)))

/-- The actual alternating and regular totals are chain homotopy equivalent. -/
def comparisonHomotopyEquiv : HomotopyEquiv (alternatingTotal k A) (regularTotal k A) where
  hom := projection k A
  inv := inclusion k A
  homotopyHomInvId := homotopyOfDifference k (projection k A ≫ inclusion k A) (𝟙 _)
    (alternatingHomotopyFamily k A) (alternating_nullMap k A)
  homotopyInvHomId := homotopyOfDifference k (inclusion k A ≫ projection k A) (𝟙 _)
    (regularHomotopyFamily k A) (regular_nullMap k A)

end ModuleCat.Algebra.Hochschild.CyclicConnes
