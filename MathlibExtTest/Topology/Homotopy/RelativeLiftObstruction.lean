/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.RelativeLiftObstruction
import MathlibExt.Topology.Homotopy.DiskCylinderRetraction
import Mathlib.Topology.Covering.FundamentalGroupCircle

/-! # Signed obstructions for prescribed circle loops at the two ends of a disk -/

open CategoryTheory Limits TopCat TopCat.RelativeLift ContinuousMap Metric Set
noncomputable section
namespace RelativeLiftTest
local notation "J" => unitInterval
private abbrev K := TopCat.of (AddCircle (1 : ℝ))
private abbrev X := TopCat.of PUnit.{1}
private abbrev b : K := ((0 : ℝ) : AddCircle (1 : ℝ))
private abbrev k : X ⟶ K := TopCat.const b
private abbrev W := TopCat.of (closedBall (0 : ℝ) 1)
private abbrev S : Set W := {z | ‖z.val‖ = 1}
private abbrev j := subspaceIncl (X := W) S
private abbrev f : W ⟶ X := isTerminalPUnit.from W
private abbrev turns (n : ℤ) := AddCircle.zsmulLoop (1 : ℝ) 0 n

private def sheetMap (n : ℤ) : X ⟶ homotopyFiber k b := by
  let q : X ⟶ pathObject K := TopCat.const
    ((turns n).toContinuousMap.comp ⟨I.homeomorph, I.homeomorph.continuous⟩)
  let L : X ⟶ homotopyFiber k b := pullback.lift
    (Limits.prod.lift (𝟙 X) (𝟙 X)) q (by
      apply Limits.prod.hom_ext <;> simp only [Limits.prod.map_fst, Limits.prod.map_snd,
        pathEndpoints, Limits.prod.lift_fst, Limits.prod.lift_snd, Category.assoc,
        Limits.prod.lift_fst_assoc, Limits.prod.lift_snd_assoc, Category.id_comp]
      · ext; exact (turns n).source.symm
      · ext; exact (turns n).target.symm)
  exact L
private abbrev sheet (n : ℤ) : homotopyFiber k b := sheetMap n PUnit.unit
private theorem read_sheet (n : ℤ) (t : J) :
    homotopyFiberPath k b (sheet n) (I.homeomorph.symm t) = turns n t := by
  let q : X ⟶ pathObject K := TopCat.const
    ((turns n).toContinuousMap.comp ⟨I.homeomorph, I.homeomorph.continuous⟩)
  have h : sheetMap n ≫ homotopyFiberPath k b = q := pullback.lift_snd ..
  exact (DFunLike.congr_fun (ConcreteCategory.congr_hom h PUnit.unit) _).trans
    (congrArg (turns n) (I.homeomorph.apply_symm_apply t))

private def given (n m : ℤ) : TopCat.of S ⟶ homotopyFiber k b :=
  TopCat.ofHom ⟨fun z ↦ if z.val.val ≤ 0 then sheet n else sheet m, by
    apply Continuous.if_le continuous_const continuous_const
      (continuous_subtype_val.comp continuous_subtype_val) continuous_const
    intro z hz; change z.val.val = 0 at hz
    have h : ‖z.val.val‖ = 1 := z.2; rw [hz, norm_zero] at h; norm_num at h⟩
private theorem lies (n m : ℤ) : given n m ≫ homotopyFiberToTotal k b = j ≫ f :=
  isTerminalPUnit.hom_ext _ _

private def cross : C(J,W) := ⟨fun t ↦ ⟨2 * t.val - 1, mem_closedBall_zero_iff.mpr
  (abs_le.mpr ⟨by linarith [t.2.1], by linarith [t.2.2]⟩)⟩, by fun_prop⟩
private def leftEnd : S := ⟨cross 0, by norm_num [cross]⟩
private def rightEnd : S := ⟨cross 1, by norm_num [cross]⟩

-- The obstruction is zero exactly when the two prescribed signed winding numbers agree.
-- The base map is constant for *every* choice of n and m.
example (n m : ℤ) :
    (∃ c : K, (obstruction j f k b (given n m) (lies n m)).hom.Homotopic (.const _ c)) ↔
      n = m := by
  rw [← exists_lift_iff_null f k b S (UnitBallCylinder.sphere_hasHomotopyExtensionProperty ℝ)
    (given n m) (lies n m)]
  constructor
  · rintro ⟨L, _, hL⟩
    let P (s t : J) := homotopyFiberPath k b (L (cross s)) (I.homeomorph.symm t)
    have low (t : J) : P 0 t = turns n t := by
      have e := ConcreteCategory.congr_hom hL leftEnd
      change L (cross 0) = _ at e; change homotopyFiberPath k b (L (cross 0)) _ = _
      rw [e]; have hs : given n m leftEnd = sheet n := by simp [given, leftEnd, cross]
      rw [hs]; exact read_sheet n t
    have high (t : J) : P 1 t = turns m t := by
      have e := ConcreteCategory.congr_hom hL rightEnd
      change L (cross 1) = _ at e; change homotopyFiberPath k b (L (cross 1)) _ = _
      rw [e]; have hs : given n m rightEnd = sheet m := by simp [given, rightEnd, cross]
      rw [hs]; exact read_sheet m t
    have h : (turns n).Homotopic (turns m) := ⟨{
      toFun := fun z ↦ P z.1 z.2
      continuous_toFun := continuous_eval.comp (((homotopyFiberPath k b).hom.continuous.comp
        (L.hom.continuous.comp (cross.continuous.comp continuous_fst))).prodMk
        (I.homeomorph.symm.continuous.comp continuous_snd))
      map_zero_left := low
      map_one_left := high
      prop' := by
        intro s t ht; rcases ht with e | e
        · subst t; change P s 0 = turns n 0; rw [(turns n).source]
          exact ConcreteCategory.congr_hom (homotopyPullbackPath_evalZero k (TopCat.const b)) _
        · have ht : t = 1 := e; subst t; change P s 1 = turns n 1; rw [(turns n).target]
          exact ConcreteCategory.congr_hom (homotopyPullbackPath_evalOne k (TopCat.const b)) _ }⟩
    have eq : Path.Homotopic.Quotient.mk (turns n) = .mk (turns m) := Quotient.sound h
    exact (AddCircle.windingNumber_zsmulLoop 0 n).symm.trans
      ((congrArg (fun q : Path.Homotopic.Quotient b b ↦
        AddCircle.windingNumber (x := b) (.of q)) eq).trans
        (AddCircle.windingNumber_zsmulLoop 0 m))
  · rintro rfl; refine ⟨TopCat.const (sheet n), isTerminalPUnit.hom_ext _ _, ?_⟩
    apply TopCat.ext; intro z; change sheet n = (if z.val.val ≤ 0 then sheet n else sheet n); simp

end RelativeLiftTest
