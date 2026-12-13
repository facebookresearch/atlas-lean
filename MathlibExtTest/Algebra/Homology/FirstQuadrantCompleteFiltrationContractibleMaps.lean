/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Tactic.NormNum
import MathlibExt.Algebra.Homology.FirstQuadrantCompleteFiltrationSpectralHomotopy
meta import Lean.Elab.Tactic.Omega

/-!
# Distinct bicomplex maps with equal complete-filtration spectral maps

The zeroth column is the two-term complex ℚ→ℚ with identity differential;
all other columns are zero. The identity and zero bicomplex maps are distinct.
An explicit vertical contraction raises degree zero to one by the identity.
Its completed stage and interval homotopies identify the two induced maps of
triangulated and abelian spectral objects, including their connecting maps.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂
open scoped ZeroObject

namespace FirstQuadrantCompleteFiltrationContractibleMaps

private abbrev C := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev c := ComplexShape.down ℕ

private abbrev cells : ℕ → C
  | 0 => Q
  | _ + 1 => 0

private abbrev rowCells (A : C) : ℕ → C
  | 0 => A
  | 1 => A
  | _ + 2 => 0

private def rowDiff (A : C) : ∀ n : ℕ, rowCells A (n + 1) ⟶ rowCells A n
  | 0 => 𝟙 A
  | _ + 1 => 0

private lemma rowDiff_sq (A : C) (n : ℕ) : rowDiff A (n + 1) ≫ rowDiff A n = 0 := by
  change (0 : rowCells A (n + 2) ⟶ rowCells A (n + 1)) ≫ rowDiff A n = 0
  exact zero_comp

private abbrev row (A : C) : ChainComplex C ℕ :=
  ChainComplex.of (rowCells A) (rowDiff A) (rowDiff_sq A)

private abbrev K : HomologicalComplex₂ C c c :=
  ChainComplex.of (fun p => row (cells p)) (fun _ => 0) (by intro n; simp)

private lemma horizontal_d_zero (p p' : ℕ) : K.d p p' = 0 := by
  simp [K, ChainComplex.of.d]

private lemma flipped_level_d_zero (q p p' : ℕ) : (K.flip.X q).d p p' = 0 := by
  change (K.d p p').f q = 0
  rw [horizontal_d_zero, HomologicalComplex.zero_f]

private def bridge : K.flip.X 0 ⟶ K.flip.X 1 where
  f p := 𝟙 (cells p)
  comm' p p' _ := by
    erw [flipped_level_d_zero, flipped_level_d_zero, comp_zero, zero_comp]

private def contractionComponent (q q' : ℕ) : K.flip.X q ⟶ K.flip.X q' :=
  if h : q = 0 ∧ q' = 1 then
    eqToHom (congrArg K.flip.X h.1) ≫ bridge ≫ eqToHom (congrArg K.flip.X h.2.symm)
  else 0

private lemma contractionComponent_zero (q q' : ℕ) (hrel : ¬c.Rel q' q) :
    contractionComponent q q' = 0 := by
  by_cases h : q = 0 ∧ q' = 1
  · obtain ⟨rfl, rfl⟩ := h
    exact False.elim (hrel rfl)
  · simp only [contractionComponent, dite_eq_right h]

private def contraction : _root_.Homotopy (flipMap (𝟙 K)) (flipMap (0 : K ⟶ K)) where
  hom := contractionComponent
  zero := contractionComponent_zero
  comm q := by
    apply HomologicalComplex.hom_ext
    intro p
    cases q with
    | zero =>
      simp [flipMap, dNext, prevD, contractionComponent, bridge, K, row,
        ChainComplex.of.d, rowDiff, rowCells] <;> rfl
    | succ q =>
      cases q with
      | zero =>
        simp [flipMap, dNext, prevD, contractionComponent, bridge, K, row,
          ChainComplex.of.d, rowDiff, rowCells] <;> rfl
      | succ q =>
        change (𝟙 (0 : C)) = _
        exact (isZero_zero C).eq_of_src _ _

example : (𝟙 K) ≠ (0 : K ⟶ K) := by
  intro h
  have h00 := congrArg (fun f : K ⟶ K => ((f.f 0).f 0).hom (1 : ℚ)) h
  exact one_ne_zero (show (1 : ℚ) = 0 from h00)

example : (K.X 0).d 1 0 ≠ 0 := by
  intro h
  have he : (K.X 0).d 1 0 = 𝟙 Q := ChainComplex.of_d (rowCells Q) (rowDiff Q) 0
  rw [he] at h
  have h00 := congrArg (fun f : Q ⟶ Q => f.hom (1 : ℚ)) h
  exact one_ne_zero (show (1 : ℚ) = 0 from h00)

example : (contraction.hom 0 1).f 0 ≠ 0 := by
  intro h
  have he : (contraction.hom 0 1).f 0 = 𝟙 Q := by
    simp [contraction, contractionComponent, bridge, cells]
  rw [he] at h
  have hz := congrArg (fun f : Q ⟶ Q => f.hom (1 : ℚ)) h
  exact one_ne_zero (show (1 : ℚ) = 0 from hz)

example : horizontalCompleteFiltrationTriangulatedSpectralObjectMap (𝟙 K) =
    horizontalCompleteFiltrationTriangulatedSpectralObjectMap (0 : K ⟶ K) :=
  horizontalCompleteFiltrationTriangulatedSpectralObjectMap_eq_of_homotopy contraction

example : horizontalCompleteFiltrationSpectralObjectMap (𝟙 K) =
    horizontalCompleteFiltrationSpectralObjectMap (0 : K ⟶ K) :=
  horizontalCompleteFiltrationSpectralObjectMap_eq_of_homotopy contraction

example (I : ComposableArrows EInt 1) :
    (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
        ((horizontalCompleteFiltrationMappingConeNatTrans (𝟙 K)).app I) =
      (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
        ((horizontalCompleteFiltrationMappingConeNatTrans (0 : K ⟶ K)).app I) := by
  exact HomotopyCategory.eq_of_homotopy _ _
    (horizontalCompleteFiltrationMappingConeHomotopy contraction I)

example : (horizontalCompleteFilteredTotalHomotopy contraction ((-1 : ℤ) : EInt)).hom
    0 1 = 0 :=
  horizontalCompleteFilteredTotalHomotopy_hom_coe_of_neg contraction (-1) (by decide) 0 1

example : (horizontalCompleteFilteredTotalHomotopy contraction ⊥).hom 0 1 = 0 :=
  horizontalCompleteFilteredTotalHomotopy_hom_bot contraction 0 1

example : (horizontalCompleteFilteredTotalHomotopy contraction ⊤).hom 0 1 =
    (verticalTotalHomotopy contraction).hom 0 1 :=
  horizontalCompleteFilteredTotalHomotopy_hom_top contraction 0 1

section GenericPreadditive

universe v u

variable {D : Type u} [Category.{v} D] [Preadditive D]
  [HasZeroObject D] [HasFiniteCoproducts D]
  {A B E : HomologicalComplex₂ D c c}

example {f g : A ⟶ B} (h : _root_.Homotopy (flipMap f) (flipMap g)) :
    horizontalCompleteFiltrationTriangulatedSpectralObjectMap f =
      horizontalCompleteFiltrationTriangulatedSpectralObjectMap g :=
  horizontalCompleteFiltrationTriangulatedSpectralObjectMap_eq_of_homotopy h

example : (horizontalCompleteFiltrationTriangulatedSpectralObjectFunctor (C := D)).map (𝟙 A) =
    𝟙 (horizontalCompleteFiltrationTriangulatedSpectralObject A) :=
  (horizontalCompleteFiltrationTriangulatedSpectralObjectFunctor (C := D)).map_id A

example (f : A ⟶ B) (g : B ⟶ E) :
    (horizontalCompleteFiltrationTriangulatedSpectralObjectFunctor (C := D)).map (f ≫ g) =
      (horizontalCompleteFiltrationTriangulatedSpectralObjectFunctor (C := D)).map f ≫
        (horizontalCompleteFiltrationTriangulatedSpectralObjectFunctor (C := D)).map g :=
  (horizontalCompleteFiltrationTriangulatedSpectralObjectFunctor (C := D)).map_comp f g

end GenericPreadditive

end FirstQuadrantCompleteFiltrationContractibleMaps
