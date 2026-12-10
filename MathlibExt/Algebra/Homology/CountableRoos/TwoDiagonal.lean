/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import Mathlib.Algebra.Homology.HomologicalBicomplex
public import Mathlib.Algebra.Homology.Opposite

/-!
# Actual integer two-diagonal models

The native integer chain bicomplex in the opposite category has copies
of the original object on total diagonals `t` and `t + 1`. Horizontal maps
retain the supplied endomorphism, and vertical maps retain the identity.
All other maps are zero. An optional finite resolution cutoff truncates
the actual cells, rather than assuming a bound on a spectral-sequence page.

The construction records the bicomplex data and support. Identifying its
chosen product total with a concrete countable Roos complex requires a
separate comparison retaining the native total signs.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex₂.CountableRoos

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  (M : C) (t : ℤ)

def Cell (b : Option ℕ) (i j : ℤ) : Prop :=
  0 ≤ j ∧ (match b with | none => True | some N => j ≤ (N : ℤ)) ∧
    (i + j = t ∨ i + j = t + 1 ∧ 1 ≤ j)

private theorem cell_total {b : Option ℕ} {i j : ℤ} (h : Cell t b i j) :
    i + j = t ∨ i + j = t + 1 := by
  exact h.2.2.imp_right And.left

def objects (b : Option ℕ) : GradedObject (ℤ × ℤ) Cᵒᵖ := by
  classical
  exact fun ij => if Cell t b ij.1 ij.2 then Opposite.op M else 0

def cellIso {b : Option ℕ} {i j : ℤ} (h : Cell t b i j) :
    objects M t b (i, j) ≅ Opposite.op M := by
  classical
  exact eqToIso (if_pos h)

def horizontal (ρ : M ⟶ M) (b : Option ℕ) (i i' j : ℤ) :
    objects M t b (i, j) ⟶ objects M t b (i', j) := by
  classical
  exact if h : Cell t b i j ∧ Cell t b i' j ∧ i = i' + 1 then
    (cellIso M t h.1).hom ≫ ρ.op ≫ (cellIso M t h.2.1).inv else 0

def vertical (b : Option ℕ) (i j j' : ℤ) :
    objects M t b (i, j) ⟶ objects M t b (i, j') := by
  classical
  exact if h : Cell t b i j ∧ Cell t b i j' ∧ j = j' + 1 then
    (cellIso M t h.1).hom ≫ (cellIso M t h.2.1).inv else 0

private theorem horizontal_shape (ρ : M ⟶ M) (b : Option ℕ) (i i' : ℤ)
    (h : ¬ (ComplexShape.down ℤ).Rel i i') (j : ℤ) :
    horizontal M t ρ b i i' j = 0 := by
  classical
  unfold horizontal
  split_ifs with hc
  · exfalso
    apply h
    change i' + 1 = i
    exact hc.2.2.symm
  · rfl

private theorem vertical_shape (b : Option ℕ) (i j j' : ℤ)
    (h : ¬ (ComplexShape.down ℤ).Rel j j') : vertical M t b i j j' = 0 := by
  classical
  unfold vertical
  split_ifs with hc
  · exfalso
    apply h
    change j' + 1 = j
    exact hc.2.2.symm
  · rfl

private theorem horizontal_square (ρ : M ⟶ M) (b : Option ℕ) (i i' i'' j : ℤ) :
    horizontal M t ρ b i i' j ≫ horizontal M t ρ b i' i'' j = 0 := by
  classical
  unfold horizontal
  split_ifs with h₁ h₂ <;> simp only [zero_comp, comp_zero]
  exfalso
  have hs := cell_total t h₁.1
  have ht := cell_total t h₁.2.1
  have hu := cell_total t h₂.2.1
  omega

private theorem vertical_square (b : Option ℕ) (i j j' j'' : ℤ) :
    vertical M t b i j j' ≫ vertical M t b i j' j'' = 0 := by
  classical
  unfold vertical
  split_ifs with h₁ h₂ <;> simp only [zero_comp, comp_zero]
  exfalso
  have hs := cell_total t h₁.1
  have ht := cell_total t h₁.2.1
  have hu := cell_total t h₂.2.1
  omega

private theorem horizontal_vertical (ρ : M ⟶ M) (b : Option ℕ) (i i' j j' : ℤ) :
    horizontal M t ρ b i i' j ≫ vertical M t b i' j j' = 0 := by
  classical
  unfold horizontal vertical
  split_ifs with h₁ h₂ <;> simp only [zero_comp, comp_zero]
  exfalso
  have hs := cell_total t h₁.1
  have ht := cell_total t h₁.2.1
  have hu := cell_total t h₂.2.1
  omega

private theorem vertical_horizontal (ρ : M ⟶ M) (b : Option ℕ) (i i' j j' : ℤ) :
    vertical M t b i j j' ≫ horizontal M t ρ b i i' j' = 0 := by
  classical
  unfold horizontal vertical
  split_ifs with h₁ h₂ <;> simp only [zero_comp, comp_zero]
  exfalso
  have hs := cell_total t h₁.1
  have ht := cell_total t h₁.2.1
  have hu := cell_total t h₂.2.1
  omega

def model (ρ : M ⟶ M) (b : Option ℕ) :
    HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ) :=
  HomologicalComplex₂.ofGradedObject (.down ℤ) (.down ℤ)
    (objects M t b) (horizontal M t ρ b) (vertical M t b)
    (horizontal_shape M t ρ b) (vertical_shape M t b)
    (horizontal_square M t ρ b) (vertical_square M t b)
    (by intro i i' j j'; rw [horizontal_vertical, vertical_horizontal])

@[simp]
theorem model_X (ρ : M ⟶ M) (b : Option ℕ) (i j : ℤ) :
    ((model M t ρ b).X i).X j = objects M t b (i, j) := rfl

@[simp]
theorem model_horizontal (ρ : M ⟶ M) (b : Option ℕ) (i i' j : ℤ) :
    ((model M t ρ b).d i i').f j = horizontal M t ρ b i i' j := rfl

@[simp]
theorem model_vertical (ρ : M ⟶ M) (b : Option ℕ) (i j j' : ℤ) :
    ((model M t ρ b).X i).d j j' = vertical M t b i j j' := rfl

def modelCellIso (ρ : M ⟶ M) {b : Option ℕ} {i j : ℤ} (h : Cell t b i j) :
    ((model M t ρ b).X i).X j ≅ Opposite.op M := cellIso M t h

theorem model_isZero_of_not_cell (ρ : M ⟶ M) (b : Option ℕ) (i j : ℤ)
    (h : ¬ Cell t b i j) : IsZero (((model M t ρ b).X i).X j) := by
  classical
  simpa only [model_X, objects, if_neg h] using isZero_zero Cᵒᵖ

theorem model_isZero_of_total_ne (ρ : M ⟶ M) (b : Option ℕ) (i j : ℤ)
    (h₀ : i + j ≠ t) (h₁ : i + j ≠ t + 1) :
    IsZero (((model M t ρ b).X i).X j) := by
  apply model_isZero_of_not_cell
  intro h
  exact (cell_total t h).elim h₀ h₁

theorem model_isZero_of_inner_negative (ρ : M ⟶ M) (b : Option ℕ) (i j : ℤ)
    (hj : j < 0) : IsZero (((model M t ρ b).X i).X j) := by
  apply model_isZero_of_not_cell
  intro h
  have hnonneg := h.1
  omega

theorem finite_model_isZero_outside (ρ : M ⟶ M) (N : ℕ) (i p : ℤ)
    (hp : p < 0 ∨ (N : ℤ) < p) : IsZero (((model M t ρ (some N)).X i).X p) := by
  apply model_isZero_of_not_cell
  intro h
  have hlo := h.1
  have hhi : p ≤ (N : ℤ) := h.2.1
  rcases hp with hp | hp <;> omega

/-- Moving the finite model to offset `N` earns the actual original-row
lower bound used by the native finite endpoint comparison. -/
theorem finite_model_isZero_of_outer_negative (ρ : M ⟶ M) (N : ℕ) (i j : ℤ)
    (hi : i < 0) :
    IsZero (((model M (N : ℤ) ρ (some N)).X i).X j) := by
  apply model_isZero_of_not_cell
  intro h
  have hupper : j ≤ (N : ℤ) := h.2.1
  have htotal := cell_total (N : ℤ) h
  omega

theorem horizontal_zero (b : Option ℕ) (i i' j : ℤ) :
    horizontal M t (0 : M ⟶ M) b i i' j = 0 := by
  classical
  unfold horizontal
  split_ifs <;> simp

/-- The first actual vertical entry is a transported identity, so the
finite model retains a real nonzero differential when its coefficient is nonzero. -/
theorem finite_vertical_transport (ρ : M ⟶ M) (N : ℕ) (hN : 1 ≤ N) :
    (modelCellIso M t ρ (show Cell t (some N) t 1 by simp [Cell]; omega)).inv ≫
        ((model M t ρ (some N)).X t).d 1 0 ≫
          (modelCellIso M t ρ (show Cell t (some N) t 0 by simp [Cell])).hom =
      𝟙 (Opposite.op M) := by
  classical
  have hs : Cell t (some N) t 1 := by simp [Cell]; omega
  have ht : Cell t (some N) t 0 := by simp [Cell]
  simp only [model_vertical, vertical, dif_pos ⟨hs, ht, rfl⟩,
    modelCellIso, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]

end HomologicalComplex₂.CountableRoos
