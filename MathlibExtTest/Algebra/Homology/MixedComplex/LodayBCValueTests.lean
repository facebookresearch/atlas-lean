/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Algebra.Homology.MixedComplex.LodayBCTotalComponents
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# Values of mixed-complex coordinate changes

Over `ZMod 12`, the chain differential is four times the identity in degree one and zero
elsewhere. The mixed operator sends `(x,y)` to `(0,3x)` in every degree. Its square is zero,
and both mixed products vanish because `4 * 3 = 0`. Both operators are nonzero.

The horizontal coordinates distinguish `-B` from `B`, including the adjacent parity change.
The column coordinates distinguish the unsigned differential from its negative and retain the
triangular factor in column two. All input maps are constructed before the coordinate APIs.
-/

noncomputable section

open CategoryTheory CategoryTheory.Preadditive Limits HomologicalComplex HomologicalComplex₂

namespace LodayBCValueTests

private abbrev R := ZMod 12
private abbrev V : ModuleCat.{0} R := ModuleCat.of R (R × R)

private def fourLinear : (R × R) →ₗ[R] (R × R) where
  toFun x := (4 * x.1, 4 * x.2)
  map_add' x y := by simp [mul_add]
  map_smul' a x := by simp [smul_eq_mul, mul_assoc, mul_left_comm]

private def threeLinear : (R × R) →ₗ[R] (R × R) where
  toFun x := (0, 3 * x.1)
  map_add' x y := by simp [mul_add]
  map_smul' a x := by simp [smul_eq_mul, mul_assoc, mul_left_comm]

private abbrev four : V ⟶ V := ModuleCat.ofHom fourLinear
private abbrev three : V ⟶ V := ModuleCat.ofHom threeLinear

private lemma three_squared : three ≫ three = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Prod.ext <;> simp [ModuleCat.comp_apply, three, threeLinear]

private lemma three_four : three ≫ four = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Prod.ext
  · change (4 : R) * 0 = 0
    exact mul_zero _
  · change (4 : R) * ((3 : R) * x.1) = 0
    rw [← mul_assoc, show (4 : R) * 3 = 0 from by decide, zero_mul]

private lemma four_three : four ≫ three = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Prod.ext
  · rfl
  · change (3 : R) * ((4 : R) * x.1) = 0
    rw [← mul_assoc, show (3 : R) * 4 = 0 from by decide, zero_mul]

private def differential (n : ℕ) : V ⟶ V := if n = 0 then four else 0

private abbrev K : ChainComplex (ModuleCat.{0} R) ℕ :=
  ChainComplex.of (fun _ => V) differential (by
    intro n
    simp [differential])

private lemma K_d (n : ℕ) : K.d (n + 1) n = differential n := by
  change ChainComplex.of.d (fun _ => V) differential (n + 1) n = differential n
  exact ChainComplex.of_d _ _ n

private lemma K_d_one_zero : K.d 1 0 = four := by
  rw [K_d]
  change (if (0 : ℕ) = 0 then four else 0) = four
  exact if_pos rfl

private abbrev M : MixedComplex (ModuleCat.{0} R) where
  underlying := K
  B _ := three
  B_sq _ := three_squared
  B_b_zero := by rw [K_d_one_zero]; exact three_four
  anticomm n := by
    rw [K_d (n + 1), K_d n]
    cases n with
    | zero => simp [differential, four_three]
    | succ n => simp [differential]

private abbrev point : V := (1, 0)

private abbrev horizontalZero : V ⟶ V :=
  (M.lodayBCCellIso 1 1 (by decide)).inv ≫
    (M.lodayBCHorizontal 0).f 1 ≫ (M.lodayBCCellIso 0 1 (by decide)).hom

private abbrev horizontalOne : V ⟶ V :=
  (M.lodayBCCellIso 1 2 (by decide)).inv ≫
    (M.lodayBCHorizontal 0).f 2 ≫ (M.lodayBCCellIso 0 2 (by decide)).hom

private lemma horizontalZero_eq : horizontalZero = -three := by
  have h := M.lodayBC_horizontal_coordinate 0 0
  simpa [horizontalZero, M, K, Units.smul_def] using h

private lemma horizontalOne_eq : horizontalOne = three := by
  have h := M.lodayBC_horizontal_coordinate 0 1
  simpa [horizontalOne, M, K, Units.smul_def] using h

private abbrev verticalOne : V ⟶ V :=
  (M.lodayBCCellIso 1 2 (by decide)).inv ≫
    (M.lodayBCColumn 1).d 2 1 ≫ (M.lodayBCCellIso 1 1 (by decide)).hom

private lemma verticalOne_eq : verticalOne = four := by
  have h := M.lodayBC_vertical_coordinate 1 0
  change verticalOne = K.d 1 0 at h
  exact h.trans K_d_one_zero

private abbrev columnCoordinate (p q : ℕ) (h : p ≤ q) : V ⟶ V :=
  (M.lodayBCCellIso p q h).inv ≫ (M.lodayBCColumnIso p).hom.f q ≫
    (M.connesBicomplexCellIso p q h).hom

private lemma columnCoordinate_eq (p q : ℕ) (h : p ≤ q) :
    columnCoordinate p q h = MixedComplex.lodayCellSign p q • (𝟙 V) := by
  rw [columnCoordinate, MixedComplex.lodayBCColumnIso_hom_f]
  let A : ModuleCat.{0} R := (M.connesBicomplex.X p).X q
  let e : A ≅ V := M.connesBicomplexCellIso p q h
  rcases Int.units_eq_one_or (MixedComplex.lodayCellSign p q) with hs | hs
  · rw [hs]
    change e.inv ≫ ((1 : ℤˣ) • 𝟙 A) ≫ e.hom = (1 : ℤˣ) • 𝟙 V
    simp only [one_smul, Category.id_comp]
    exact e.inv_hom_id
  · rw [hs]
    change e.inv ≫ (((-1 : ℤˣ) • 𝟙 A) ≫ e.hom) = (-1 : ℤˣ) • 𝟙 V
    simp only [Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul]
    have h₁ : e.inv ≫ ((-𝟙 A) ≫ e.hom) = e.inv ≫ (-(𝟙 A ≫ e.hom)) :=
      congrArg (fun f : A ⟶ V => e.inv ≫ f) (Preadditive.neg_comp (𝟙 A) e.hom)
    have h₂ : e.inv ≫ (-(𝟙 A ≫ e.hom)) = -(e.inv ≫ (𝟙 A ≫ e.hom)) :=
      Preadditive.comp_neg e.inv (𝟙 A ≫ e.hom)
    have h₃ : e.inv ≫ (𝟙 A ≫ e.hom) = 𝟙 V :=
      (congrArg (fun f : A ⟶ V => e.inv ≫ f) (Category.id_comp e.hom)).trans e.inv_hom_id
    exact h₁.trans (h₂.trans (congrArg (fun f : V ⟶ V => -f) h₃))

example : (M.B 0).hom point = (0, 3) := by
  norm_num [M, three, threeLinear, point]

example : (K.d 1 0).hom point = (4, 0) := by
  rw [K_d_one_zero]
  norm_num [four, fourLinear, point]

example : horizontalZero.hom point = (0, 9) := by
  rw [horizontalZero_eq]
  change ((0, -3) : ZMod 12 × ZMod 12) = (0, 9)
  decide

example : horizontalOne.hom point = (0, 3) := by
  rw [horizontalOne_eq]
  norm_num [three, threeLinear, point]

example : horizontalZero.hom point ≠ (M.B 0).hom point := by
  rw [horizontalZero_eq]
  change ((0, -3) : ZMod 12 × ZMod 12) ≠ (0, 3)
  decide

example : horizontalOne.hom point ≠ -(M.B 1).hom point := by
  rw [horizontalOne_eq]
  change ((0, 3) : ZMod 12 × ZMod 12) ≠ -(0, 3)
  decide

example : verticalOne.hom point = (4, 0) := by
  rw [verticalOne_eq]
  norm_num [four, fourLinear, point]

example : verticalOne.hom point ≠ (-four).hom point := by
  rw [verticalOne_eq]
  change ((4, 0) : ZMod 12 × ZMod 12) ≠ (-4, 0)
  decide

example : (columnCoordinate 1 1 (by decide)).hom point = (11, 0) := by
  rw [columnCoordinate_eq]
  have hs : MixedComplex.lodayCellSign 1 1 = (-1 : ℤˣ) := by
    norm_num [MixedComplex.lodayCellSign, MixedComplex.lodayColumnSign,
      ComplexShape.ε_down_ℕ]
  rw [hs]
  simp only [Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul]
  change -((1, 0) : ZMod 12 × ZMod 12) = (11, 0)
  decide

example : (columnCoordinate 1 2 (by decide)).hom point = point := by
  rw [columnCoordinate_eq]
  norm_num [MixedComplex.lodayCellSign, MixedComplex.lodayColumnSign,
    ComplexShape.ε_down_ℕ, Units.smul_def, point]

example : (columnCoordinate 2 2 (by decide)).hom point = (11, 0) := by
  rw [columnCoordinate_eq]
  have hs : MixedComplex.lodayCellSign 2 2 = (-1 : ℤˣ) := by
    norm_num [MixedComplex.lodayCellSign, MixedComplex.lodayColumnSign,
      ComplexShape.ε_down_ℕ]
  rw [hs]
  simp only [Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul]
  change -((1, 0) : ZMod 12 × ZMod 12) = (11, 0)
  decide

example : (columnCoordinate 2 2 (by decide)).hom point ≠ point := by
  rw [columnCoordinate_eq]
  have hs : MixedComplex.lodayCellSign 2 2 = (-1 : ℤˣ) := by
    norm_num [MixedComplex.lodayCellSign, MixedComplex.lodayColumnSign,
      ComplexShape.ε_down_ℕ]
  rw [hs]
  simp only [Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul]
  change -((1, 0) : ZMod 12 × ZMod 12) ≠ (1, 0)
  decide

private def detectComponent (p q : ℕ) (_h : p + q = 2) :
    (M.connesBicomplex.X p).X q ⟶ V :=
  if hpq : (p, q) = (1, 1) then
    eqToHom (congrArg (fun a : ℕ × ℕ => (M.connesBicomplex.X a.1).X a.2) hpq) ≫
      (M.connesBicomplexCellIso 1 1 (by decide)).hom
  else 0

private abbrev totalDetector : (M.connesBicomplex.total (ComplexShape.down ℕ)).X 2 ⟶ V :=
  M.connesBicomplex.totalDesc detectComponent

private lemma totalDetector_cell :
    M.connesBicomplex.ιTotal (ComplexShape.down ℕ) 1 1 2 rfl ≫ totalDetector =
      (M.connesBicomplexCellIso 1 1 (by decide)).hom := by
  rw [HomologicalComplex₂.ι_totalDesc]
  simp [detectComponent]

private abbrev totalPoint : (M.lodayBCBicomplex.total (ComplexShape.down ℕ)).X 2 :=
  (M.lodayBCBicomplex.ιTotal (ComplexShape.down ℕ) 1 1 2 rfl).hom
    ((M.lodayBCCellIso 1 1 (by decide)).inv.hom point)

private lemma totalImage_value :
    totalDetector.hom ((M.lodayBCTotalIso.hom.f 2).hom totalPoint) = (11, 0) := by
  let A : ModuleCat.{0} R := (M.connesBicomplex.X 1).X 1
  let U : ModuleCat.{0} R := (M.lodayBCBicomplex.total (ComplexShape.down ℕ)).X 2
  let W : ModuleCat.{0} R := (M.connesBicomplex.total (ComplexShape.down ℕ)).X 2
  let e : A ≅ V := M.connesBicomplexCellIso 1 1 (by decide)
  let i : A ⟶ U := M.lodayBCBicomplex.ιTotal (ComplexShape.down ℕ) 1 1 2 rfl
  let j : A ⟶ W := M.connesBicomplex.ιTotal (ComplexShape.down ℕ) 1 1 2 rfl
  let t : U ⟶ W := M.lodayBCTotalIso.hom.f 2
  let d : W ⟶ V := totalDetector
  have hs : MixedComplex.lodayCellSign 1 1 = (-1 : ℤˣ) := by
    norm_num [MixedComplex.lodayCellSign, MixedComplex.lodayColumnSign,
      ComplexShape.ε_down_ℕ]
  have hiRaw : i ≫ t = (MixedComplex.lodayCellSign 1 1 • 𝟙 A) ≫ j :=
    M.lodayBCTotalIso_ι 1 1 2 rfl
  have hiScalar : MixedComplex.lodayCellSign 1 1 • 𝟙 A = -𝟙 A := by
    rw [hs]
    simp only [Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul]
  have hi : i ≫ t = (-𝟙 A) ≫ j :=
    hiRaw.trans (congrArg (fun f : A ⟶ A => f ≫ j) hiScalar)
  have hj : i ≫ t = -j :=
    hi.trans ((Preadditive.neg_comp (𝟙 A) j).trans
      (congrArg (fun f : A ⟶ W => -f) (Category.id_comp j)))
  have hr : j ≫ d = e.hom := totalDetector_cell
  have hh : (i ≫ t) ≫ d = -e.hom :=
    (congrArg (fun f : A ⟶ W => f ≫ d) hj).trans
      ((Preadditive.neg_comp j d).trans (congrArg (fun f : A ⟶ V => -f) hr))
  have he : e.inv ≫ ((i ≫ t) ≫ d) = -𝟙 V :=
    (congrArg (fun f : A ⟶ V => e.inv ≫ f) hh).trans
      ((Preadditive.comp_neg e.inv e.hom).trans
        (congrArg (fun f : V ⟶ V => -f) e.inv_hom_id))
  have hv := congrArg (fun f : V ⟶ V => f.hom point) he
  simp only [ModuleCat.hom_comp, ModuleCat.hom_neg, ModuleCat.hom_id,
    LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply] at hv
  change totalDetector.hom ((M.lodayBCTotalIso.hom.f 2).hom totalPoint) = -point at hv
  exact hv.trans (by
    change -((1, 0) : ZMod 12 × ZMod 12) = (11, 0)
    decide)

example : totalDetector.hom ((M.lodayBCTotalIso.hom.f 2).hom totalPoint) = (11, 0) :=
  totalImage_value

example : (M.lodayBCTotalIso.hom.f 2).hom totalPoint ≠ 0 := by
  intro h
  have hv := totalImage_value
  rw [h, map_zero] at hv
  have hc : (0 : ZMod 12) = 11 := congrArg Prod.fst hv
  exact (by decide : (0 : ZMod 12) ≠ 11) hc

example : totalPoint ≠ 0 := by
  intro h
  have hv := totalImage_value
  rw [h, map_zero, map_zero] at hv
  have hc : (0 : ZMod 12) = 11 := congrArg Prod.fst hv
  exact (by decide : (0 : ZMod 12) ≠ 11) hc

example : totalDetector.hom ((M.lodayBCTotalIso.hom.f 2).hom totalPoint) ≠ point := by
  rw [totalImage_value]
  change ((11, 0) : ZMod 12 × ZMod 12) ≠ (1, 0)
  decide

end LodayBCValueTests
