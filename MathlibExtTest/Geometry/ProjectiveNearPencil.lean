/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.ProjectiveNearPencil
public import Mathlib.Basic.Real.Basic

/-!
# Tests for near-pencils of projective lines

In the real projective plane, with `x = 0`, `y = 0`, `z = 0` and `x + y = 0` the lines of
coordinate vectors `(1, 0, 0)`, `(0, 1, 0)`, `(0, 0, 1)` and `(1, 1, 0)`:

* the three coordinate lines, which have no common point while any two of them meet, form a
  near-pencil;
* the pencil `x = 0`, `y = 0`, `x + y = 0` through `(0 : 0 : 1)` is not a near-pencil;
* adding `z = 0` to that pencil gives a near-pencil of four lines, by the characterization through
  the lines that pass through one point.
-/

set_option autoImplicit false

open scoped LinearAlgebra.Projectivization
open MathlibExt.Geometry.ProjectiveNearPencil Projectivization

namespace MathlibExtTest.Geometry.ProjectiveNearPencil

open Classical

/-- The line `x = 0`, or the point `(1 : 0 : 0)`. -/
noncomputable def e₁ : ℙ ℝ (Fin 3 → ℝ) := mk ℝ ![1, 0, 0] (by simp)

/-- The line `y = 0`, or the point `(0 : 1 : 0)`. -/
noncomputable def e₂ : ℙ ℝ (Fin 3 → ℝ) := mk ℝ ![0, 1, 0] (by simp)

/-- The line `z = 0`, or the point `(0 : 0 : 1)`. -/
noncomputable def e₃ : ℙ ℝ (Fin 3 → ℝ) := mk ℝ ![0, 0, 1] (by simp)

/-- The line `x + y = 0`, or the point `(1 : 1 : 0)`. -/
noncomputable def f : ℙ ℝ (Fin 3 → ℝ) := mk ℝ ![1, 1, 0] (by simp)

/-- Two points are distinct when one is orthogonal to a third point and the other is not. -/
theorem ne_of_orthogonal {a b c : ℙ ℝ (Fin 3 → ℝ)} (ha : a.orthogonal c) (hb : ¬ b.orthogonal c) :
    a ≠ b := by
  rintro rfl
  exact hb ha

theorem e₁_ne_e₂ : e₁ ≠ e₂ :=
  ne_of_orthogonal (c := e₂) (by simp [e₁, e₂, orthogonal_mk, dotProduct, Fin.sum_univ_three])
    (by simp [e₂, orthogonal_mk, dotProduct, Fin.sum_univ_three])

theorem e₁_ne_e₃ : e₁ ≠ e₃ :=
  ne_of_orthogonal (c := e₃) (by simp [e₁, e₃, orthogonal_mk, dotProduct, Fin.sum_univ_three])
    (by simp [e₃, orthogonal_mk, dotProduct, Fin.sum_univ_three])

theorem e₂_ne_e₃ : e₂ ≠ e₃ :=
  ne_of_orthogonal (c := e₃) (by simp [e₂, e₃, orthogonal_mk, dotProduct, Fin.sum_univ_three])
    (by simp [e₃, orthogonal_mk, dotProduct, Fin.sum_univ_three])

theorem e₁_ne_f : e₁ ≠ f :=
  ne_of_orthogonal (c := e₂) (by simp [e₁, e₂, orthogonal_mk, dotProduct, Fin.sum_univ_three])
    (by simp [f, e₂, orthogonal_mk, dotProduct, Fin.sum_univ_three])

theorem e₂_ne_f : e₂ ≠ f :=
  ne_of_orthogonal (c := e₁) (by simp [e₁, e₂, orthogonal_mk, dotProduct, Fin.sum_univ_three])
    (by simp [f, e₁, orthogonal_mk, dotProduct, Fin.sum_univ_three])

theorem e₃_ne_f : e₃ ≠ f :=
  ne_of_orthogonal (c := e₁) (by simp [e₁, e₃, orthogonal_mk, dotProduct, Fin.sum_univ_three])
    (by simp [f, e₁, orthogonal_mk, dotProduct, Fin.sum_univ_three])

/-- The point `(0 : 0 : 1)` lies on `x = 0`, `y = 0` and `x + y = 0`. -/
theorem e₃_orthogonal : e₃.orthogonal e₁ ∧ e₃.orthogonal e₂ ∧ e₃.orthogonal f := by
  simp [e₁, e₂, e₃, f, orthogonal_mk, dotProduct, Fin.sum_univ_three]

/-- No point lies on all three coordinate lines. -/
theorem not_isConcurrent_coordinate : ¬ IsConcurrent ({e₁, e₂, e₃} : Finset (ℙ ℝ (Fin 3 → ℝ))) := by
  rintro ⟨p, hp⟩
  induction p using Projectivization.ind with
  | h v hv =>
    have h₁ := hp e₁ (by simp)
    have h₂ := hp e₂ (by simp)
    have h₃ := hp e₃ (by simp)
    simp only [e₁, e₂, e₃, orthogonal_mk, dotProduct, Fin.sum_univ_three] at h₁ h₂ h₃
    simp at h₁ h₂ h₃
    exact hv (funext fun i => by fin_cases i <;> simpa)

/-- The three coordinate lines form a near-pencil: any two of them meet, all three do not. -/
theorem isNearPencil_coordinate : IsNearPencil ({e₁, e₂, e₃} : Finset (ℙ ℝ (Fin 3 → ℝ))) := by
  refine ⟨⟨{e₁, e₂}, by simp [Finset.subset_iff], ?_, e₃, ?_⟩, not_isConcurrent_coordinate⟩
  · rw [Finset.card_pair e₁_ne_e₂, Finset.card_insert_of_notMem (by simp [e₁_ne_e₂, e₁_ne_e₃]),
      Finset.card_pair e₂_ne_e₃]
  · simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨e₃_orthogonal.1, e₃_orthogonal.2.1⟩

/-- The pencil `x = 0`, `y = 0`, `x + y = 0` through `(0 : 0 : 1)` is not a near-pencil. -/
theorem not_isNearPencil_pencil : ¬ IsNearPencil ({e₁, e₂, f} : Finset (ℙ ℝ (Fin 3 → ℝ))) := by
  rintro ⟨-, hnot⟩
  refine hnot ⟨e₃, ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  exact e₃_orthogonal

/-- Adding the line `z = 0` to the pencil gives a near-pencil of four lines: the point
`(0 : 0 : 1)` lies on exactly three of them. -/
theorem isNearPencil_pencil_add :
    IsNearPencil ({e₁, e₂, f, e₃} : Finset (ℙ ℝ (Fin 3 → ℝ))) := by
  have hcard : ({e₁, e₂, f, e₃} : Finset (ℙ ℝ (Fin 3 → ℝ))).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [e₁_ne_e₂, e₁_ne_f, e₁_ne_e₃]),
      Finset.card_insert_of_notMem (by simp [e₂_ne_f, e₂_ne_e₃]), Finset.card_pair e₃_ne_f.symm]
  have he₃ : ¬ e₃.orthogonal e₃ := by simp [e₃, orthogonal_mk, dotProduct, Fin.sum_univ_three]
  have hfilter : ({e₁, e₂, f, e₃} : Finset (ℙ ℝ (Fin 3 → ℝ))).filter (fun ℓ => e₃.orthogonal ℓ) =
      {e₁, e₂, f} := by
    rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
    simp [e₃_orthogonal.1, e₃_orthogonal.2.1, e₃_orthogonal.2.2, he₃]
  rw [isNearPencil_iff (by omega)]
  refine ⟨e₃, ?_⟩
  rw [hfilter, hcard, Finset.card_insert_of_notMem (by simp [e₁_ne_e₂, e₁_ne_f]),
    Finset.card_pair e₂_ne_f]

end MathlibExtTest.Geometry.ProjectiveNearPencil
