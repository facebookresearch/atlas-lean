/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.CoverPermutation
import MathlibExt.AlgebraicTopology.SingularHomology.Reduced
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Analysis.Convex.Contractible

noncomputable section

open CategoryTheory Limits AlgebraicTopology Opposite AddCommGrpCat
open LocalCoefficientSystem.Cover
open scoped Simplicial unitInterval

private abbrev R := TopCat.of ℝ
private abbrev T := TopCat.of (AddCircle (1 : ℝ))
private def p : R ⟶ T := TopCat.ofHom ⟨_, (AddCircle.isCoveringMap_coe (1 : ℝ)).continuous⟩
private lemma hp : IsCoveringMap p := AddCircle.isCoveringMap_coe (1 : ℝ)
private abbrev A := of (ZMod 6)
private abbrev x : T := p (0 : ℝ)
private def zeroSheet : p ⁻¹' {x} := ⟨0, rfl⟩
private def oneSheet : p ⁻¹' {x} := ⟨1, by
  change ((1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ))
  simp⟩
private def once : Path x x := AddCircle.zsmulLoop (1 : ℝ) 0 1

-- The lift of the positive loop starts at 0 and ends at 1, not back at 0.
private lemma endpoint : hp.monodromy (.mk once) zeroSheet = oneSheet := by
  let lift : C(I, ℝ) := ⟨(↑), continuous_subtype_val⟩
  apply Subtype.ext
  refine (hp.monodromy_eq_apply_one (Γ := lift) ?_ rfl).trans rfl
  funext t
  change ((t.val : ℝ) : AddCircle (1 : ℝ)) = AddCircle.zsmulLoop (1 : ℝ) 0 1 t
  simp [AddCircle.zsmulLoop]

private abbrev fiber := p ⁻¹' {x}
private abbrev L := permutationSystem p hp A

-- Inspect the transported coefficient on one particular sheet of an infinite-sheeted cover.
set_option backward.isDefEq.respectTransparency false in
example : ∃ d : L.obj ⟨x⟩ ⟶ A,
    Sigma.ι (fun _ : fiber ↦ A) zeroSheet ≫ d = 0 ∧
      Sigma.ι (fun _ : fiber ↦ A) zeroSheet ≫ (L.transport (.mk once)).hom ≫ d = 𝟙 A := by
  classical
  let d := Sigma.desc (fun e : fiber ↦ if e.val = 1 then 𝟙 A else 0)
  refine ⟨d, ?_, ?_⟩
  · change Sigma.ι _ zeroSheet ≫ Sigma.desc _ = 0
    rw [Sigma.ι_comp_desc]; simp [zeroSheet]
  · rw [← Category.assoc, ι_transport p hp A, endpoint]
    change Sigma.ι (fun _ : fiber ↦ A) oneSheet ≫ d = 𝟙 A
    simp [d, oneSheet]

-- The upstairs space is contractible. Regular coefficients downstairs give Z/6 in degree
-- zero and zero in every positive degree, despite the infinitely many fiber summands.
example : L.singularChainComplex.homology 0 ≅ A :=
  homologyIso p hp A 0 ≪≫ singularHomologyZeroIso_of_contractible AddCommGrpCat A ℝ

example (n : ℕ) : IsZero (L.singularChainComplex.homology (n + 1)) :=
  (isZero_singularHomology_of_contractible AddCommGrpCat A (n + 1) (by omega) ℝ).of_iso
    (homologyIso p hp A (n + 1))

-- Distinct constant upstairs 0-simplices project to the same downstairs simplex. Their
-- difference is nonzero as a chain but is killed by the sheet-forgetting augmentation.
private def point (r : ℝ) : (TopCat.toSSet.obj R) _⦋0⦌ :=
  (R.toSSetObjEquiv _).symm (ContinuousMap.const _ r)

private def element (r : ℝ) : A ⟶ L.singularChainComplex.X 0 :=
  (TopCat.toSSet.obj R).ιChainComplex (point r) ≫ (chainIso p hp A).hom.f 0

set_option backward.isDefEq.respectTransparency false in
example : element 1 - element 0 ≠ 0 ∧
    (element 1 - element 0) ≫ (augmentation p hp A).f 0 = 0 := by
  classical
  constructor
  · intro h
    have he : element 1 = element 0 := sub_eq_zero.mp h
    let e := (HomologicalComplex.eval _ _ 0).mapIso (chainIso p hp A)
    have hi : (TopCat.toSSet.obj R).ιChainComplex (R := A) (point 1) =
        (TopCat.toSSet.obj R).ιChainComplex (point 0) := (cancel_mono e.hom).mp he
    let detect := Sigma.desc (fun t : (TopCat.toSSet.obj R) _⦋0⦌ ↦
      if (R.toSSetObjEquiv _ t) (Convexity.StdSimplex.single 0) = 1 then 𝟙 A else 0)
    have hm := congrArg (· ≫ detect) hi
    change Sigma.ι (fun _ : (TopCat.toSSet.obj R) _⦋0⦌ ↦ A) (point 1) ≫ detect =
      Sigma.ι (fun _ : (TopCat.toSSet.obj R) _⦋0⦌ ↦ A) (point 0) ≫ detect at hm
    dsimp only [detect] at hm
    rw [Sigma.ι_comp_desc, Sigma.ι_comp_desc] at hm
    have hz : (𝟙 A : A ⟶ A) = 0 := by simpa [point] using hm
    have h10 : (1 : ZMod 6) = 0 := ConcreteCategory.congr_hom hz 1
    exact (show (1 : ZMod 6) ≠ 0 by decide) h10
  · rw [Preadditive.sub_comp, sub_eq_zero]
    simp only [element, ι_chainIso_hom, simplexSheet_augmentation]
    congr 1
    apply (T.toSSetObjEquiv _).injective
    ext t
    exact oneSheet.property

-- The boundary of the lifted interval [0,1] also fixes the sign and the first-face transport.
private def arc : (TopCat.toSSet.obj R) _⦋1⦌ :=
  (R.toSSetObjEquiv _).symm ⟨fun w ↦ w.weights 1, Convexity.StdSimplex.continuous_weights_apply ..⟩

private lemma face_zero : (TopCat.toSSet.obj R).δ 0 arc = point 1 := by
  apply (R.toSSetObjEquiv _).injective
  ext t
  obtain rfl : t = Convexity.StdSimplex.single 0 := Subsingleton.elim _ _
  change (Convexity.StdSimplex.map (0 : Fin 2).succAbove
    (Convexity.StdSimplex.single (0 : Fin 1))).weights 1 = (1 : ℝ)
  rw [Convexity.StdSimplex.map_single]
  change (Finsupp.single (1 : Fin 2) (1 : ℝ)) 1 = 1
  exact Finsupp.single_eq_same

private lemma face_one : (TopCat.toSSet.obj R).δ 1 arc = point 0 := by
  apply (R.toSSetObjEquiv _).injective
  ext t
  obtain rfl : t = Convexity.StdSimplex.single 0 := Subsingleton.elim _ _
  change (Convexity.StdSimplex.map (1 : Fin 2).succAbove
    (Convexity.StdSimplex.single (0 : Fin 1))).weights 1 = (0 : ℝ)
  rw [Convexity.StdSimplex.map_single]
  change (Finsupp.single (0 : Fin 2) (1 : ℝ)) 1 = 0
  exact Finsupp.single_eq_of_ne (by decide)

set_option backward.isDefEq.respectTransparency false in
example : (TopCat.toSSet.obj R).ιChainComplex arc ≫ (chainIso p hp A).hom.f 1 ≫
    L.singularChainComplex.d 1 0 = element 1 - element 0 := by
  let C := (TopCat.toSSet.obj R).chainComplex A
  have hd : (TopCat.toSSet.obj R).ιChainComplex arc ≫ C.d 1 0 =
      (TopCat.toSSet.obj R).ιChainComplex (R := A) (point 1) -
        (TopCat.toSSet.obj R).ιChainComplex (point 0) := by
    rw [show (TopCat.toSSet.obj R).ιChainComplex arc ≫ C.d 1 0 = _ from
      SSet.ιChainComplex_d _ A arc]
    rw [Fin.sum_univ_two, face_zero, face_one]
    simp [sub_eq_add_neg]
  rw [(chainIso p hp A).hom.comm 1 0, ← Category.assoc]
  change ((TopCat.toSSet.obj R).ιChainComplex arc ≫ C.d 1 0) ≫ _ = _
  rw [hd, Preadditive.sub_comp]
  rfl
