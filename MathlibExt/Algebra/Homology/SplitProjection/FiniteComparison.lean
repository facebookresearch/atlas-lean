/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.PartialTotalCoefficientComparison
public import MathlibExt.Algebra.Homology.SplitProjection.Classes

/-!
# Finite comparison for the arbitrary-abelian split-projection model

The existing projector column has homology equal to its second summand in degrees
zero and one. Its original coefficient map is a quasi-isomorphism exactly when
the second coefficient is invertible. This gives finite partial-total comparison
for the existing two-column grid and its coefficient images.

When the first object is nonzero, the grid map `(0,g)` is neither monic nor epic.
Its finite partial totals are nevertheless quasi-isomorphic when `g` is invertible.
The original second-summand class is nonzero whenever that summand is nonzero.
All statements apply in an arbitrary abelian category and use the existing model.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u v u' v'

namespace HomologicalComplex₂.SplitProjection

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A B A' B' : C}

/-- The actual projector-column map is a quasi-isomorphism precisely when its
surviving second coefficient map is invertible. -/
theorem quasiIso_columnMap_iff (f : A ⟶ A') (g : B ⟶ B') :
    QuasiIso (columnMap f g) ↔ IsIso g := by
  constructor
  · intro h
    letI : QuasiIso (columnMap f g) := h
    haveI : IsIso ((columnHomologyZeroIso A B).hom ≫ g) := by
      rw [← columnHomologyZeroIso_hom_naturality f g]
      infer_instance
    exact IsIso.of_isIso_comp_left (columnHomologyZeroIso A B).hom g
  · intro h
    letI : IsIso g := h
    rw [HomologicalComplex.quasiIso_iff]
    intro q
    cases q with
    | zero =>
        rw [HomologicalComplex.quasiIsoAt_iff_isIso_homologyMap]
        haveI : IsIso (HomologicalComplex.homologyMap (columnMap f g) 0 ≫
            (columnHomologyZeroIso A' B').hom) := by
          rw [columnHomologyZeroIso_hom_naturality f g]
          infer_instance
        exact IsIso.of_isIso_comp_right _ (columnHomologyZeroIso A' B').hom
    | succ q =>
        cases q with
        | zero =>
            rw [HomologicalComplex.quasiIsoAt_iff_isIso_homologyMap]
            haveI : IsIso (HomologicalComplex.homologyMap (columnMap f g) 1 ≫
                (columnHomologyOneIso A' B').hom) := by
              rw [columnHomologyOneIso_hom_naturality f g]
              infer_instance
            exact IsIso.of_isIso_comp_right _ (columnHomologyOneIso A' B').hom
        | succ q =>
            have hK : (column A B).ExactAt (q + 2) :=
              HomologicalComplex.ExactAt.of_isZero
                (column_X_isZero_of_gt_one A B (q + 2)
                  (Nat.succ_lt_succ (Nat.zero_lt_succ q)))
            have hL : (column A' B').ExactAt (q + 2) :=
              HomologicalComplex.ExactAt.of_isZero
                (column_X_isZero_of_gt_one A' B' (q + 2)
                  (Nat.succ_lt_succ (Nat.zero_lt_succ q)))
            exact (HomologicalComplex.quasiIsoAt_iff_exactAt (columnMap f g) (q + 2) hK).2 hL

/-- Invertibility of the surviving coefficient makes every original row map of
the existing grid a quasi-isomorphism. -/
theorem quasiIso_gridMap_row (f : A ⟶ A') (g : B ⟶ B') [IsIso g] (p : ℕ) :
    QuasiIso ((gridMap f g).f p) := by
  cases p with
  | zero => exact (quasiIso_columnMap_iff f g).2 inferInstance
  | succ p =>
      cases p with
      | zero => exact (quasiIso_columnMap_iff f g).2 inferInstance
      | succ p =>
          change QuasiIso (0 : (0 : ChainComplex C ℕ) ⟶ 0)
          haveI : IsIso (0 : (0 : ChainComplex C ℕ) ⟶ 0) :=
            ⟨⟨0, (isZero_zero (ChainComplex C ℕ)).eq_of_src _ _,
              (isZero_zero (ChainComplex C ℕ)).eq_of_src _ _⟩⟩
          infer_instance

/-- Every actual finite partial-total map of the grid is a quasi-isomorphism
when its surviving coefficient is invertible. -/
theorem quasiIso_gridPartialTotalMap (f : A ⟶ A') (g : B ⟶ B') [IsIso g] (N : ℕ) :
    QuasiIso ((grid A B).partialTotalHom (gridMap f g) N) :=
  quasiIso_partialTotalHom_of_rows (gridMap f g) N (fun p _ ↦ quasiIso_gridMap_row f g p)

private theorem first_grid_projection_ne_zero (A B : C) (hA : ¬ IsZero A) :
    gridMap (𝟙 A) (0 : B ⟶ B) ≠ 0 := by
  intro h
  have hc := congrArg (fun φ : grid A B ⟶ grid A B ↦ (φ.f 0).f 0) h
  change biprod.map (𝟙 A) (0 : B ⟶ B) = 0 at hc
  have hi := ((biprod.inl : A ⟶ A ⊞ B) ≫= hc) =≫ (biprod.fst : A ⊞ B ⟶ A)
  have hid : 𝟙 A = 0 := by
    simpa only [Category.assoc, biprod.inl_map_assoc, Category.id_comp, biprod.inl_fst,
      comp_zero, zero_comp] using hi
  exact hA ((IsZero.iff_id_eq_zero).2 hid)

/-- Killing a nonzero first object makes the original grid coefficient map fail
to be monic, regardless of its surviving second coefficient. -/
theorem gridMap_zero_first_not_mono (A B : C) (hA : ¬ IsZero A) (g : B ⟶ B) :
    ¬ Mono (gridMap (0 : A ⟶ A) g) := by
  intro h
  letI := h
  apply first_grid_projection_ne_zero A B hA
  apply (cancel_mono (gridMap (0 : A ⟶ A) g)).1
  simp only [gridMap_comp, Category.id_comp, comp_zero, zero_comp, gridMap_zero]

/-- The same original grid map fails to be epic when its first object is nonzero. -/
theorem gridMap_zero_first_not_epi (A B : C) (hA : ¬ IsZero A) (g : B ⟶ B) :
    ¬ Epi (gridMap (0 : A ⟶ A) g) := by
  intro h
  letI := h
  apply first_grid_projection_ne_zero A B hA
  apply (cancel_epi (gridMap (0 : A ⟶ A) g)).1
  simp only [gridMap_comp, Category.comp_id, comp_zero, zero_comp, gridMap_zero]

/-- The original projector-column class is nonzero whenever its surviving
second object is nonzero. -/
theorem columnZeroClass_ne_zero (A B : C) (hB : ¬ IsZero B) : columnZeroClass A B ≠ 0 := by
  intro h
  have hr := columnZeroClass_read A B
  rw [h, zero_comp] at hr
  exact hB ((IsZero.iff_id_eq_zero).2 hr.symm)

section Coefficients

variable {D : Type u'} [Category.{v'} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [F.PreservesHomology]

/-- Homology-preserving coefficient transport retains the quasi-isomorphism of
the actual finite partial-total map of the mapped grid. -/
theorem quasiIso_mappedGridPartialTotalMap (f : A ⟶ A') (g : B ⟶ B') [IsIso g] (N : ℕ) :
    QuasiIso ((mapBicomplex F (grid A B)).partialTotalHom
      ((mapBicomplexFunctor F).map (gridMap f g)) N) :=
  quasiIso_partialTotalHom_mapBicomplex_of_rows F (gridMap f g) N
    (fun p _ ↦ quasiIso_gridMap_row f g p)

end Coefficients

end HomologicalComplex₂.SplitProjection
