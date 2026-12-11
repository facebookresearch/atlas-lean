/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.HalfSpaceBoundary
import MathlibExt.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Data.ZMod.Basic

/-! # Distinguishing the boundary and the interior of the entire unit interval -/

open CategoryTheory Limits Set AlgebraicTopology HalfSpaceBoundary

noncomputable section

private abbrev X := TopCat.of unitInterval
private abbrev P (t : unitInterval) := TopPair.ofSubset (X := X) ({t}ᶜ : Set X)
private abbrev G := AddCommGrpCat.of (ZMod 4)
private abbrev H (t : unitInterval) := (relativeSingularHomologyFunctor _ G 1).obj (P t)
private instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

private lemma vanish_left (V : AddCommGrpCat.{0}) (n : ℕ) :
    IsZero ((relativeSingularHomologyFunctor _ V n).obj (P 0)) := by
  apply isZero_local_of_face (n := 1) (x := (0 : unitInterval)) (X := X)
    (IccLeftChart 0 1) isClosed_singleton _ _ V n
  · exact (zero_lt_one : (0 : ℝ) < 1)
  · change (0 : ℝ) - 0 = 0; exact sub_self _

private lemma vanish_right (V : AddCommGrpCat.{0}) (n : ℕ) :
    IsZero ((relativeSingularHomologyFunctor _ V n).obj (P 1)) := by
  apply isZero_local_of_face (n := 1) (x := (1 : unitInterval)) (X := X)
    (IccRightChart 0 1) isClosed_singleton _ _ V n
  · exact (zero_lt_one : (0 : ℝ) < 1)
  · change (1 : ℝ) - 1 = 0; exact sub_self _

private lemma interior_class (t : unitInterval) (h₀ : t ≠ 0) (h₁ : t ≠ 1) :
    ∃ a : H t, a ≠ 0 := by
  classical
  let p : (P t).snd := ⟨0, h₀.symm⟩
  let q : (P t).snd := ⟨1, h₁.symm⟩
  have sep : ZerothHomotopy.mk p ≠ ZerothHomotopy.mk q := by
    intro h
    obtain ⟨path⟩ := (Quotient.exact h : Joined p q)
    let f (a : unitInterval) : ℝ := (path a).val.val
    have hc : _root_.IsPreconnected (range f) := isPreconnected_range
      (continuous_subtype_val.comp (continuous_subtype_val.comp path.continuous))
    have left : (0 : ℝ) ∈ range f := ⟨0, congrArg (fun y : (P t).snd => y.val.val) path.source⟩
    have right : (1 : ℝ) ∈ range f := ⟨1, congrArg (fun y : (P t).snd => y.val.val) path.target⟩
    obtain ⟨z, hz⟩ := hc.Icc_subset left right t.property
    exact (path z).property (Subtype.ext hz)
  let d := pointHomologyClass G (P t).snd q - pointHomologyClass G (P t).snd p
  let F := (singularHomologyFunctor AddCommGrpCat.{0} 0).obj G
  have hd : d ≫ F.map (P t).map = 0 := by
    have : ContractibleSpace unitInterval :=
      (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, le_rfl, zero_le_one⟩
    have : Subsingleton (ZerothHomotopy (P t).fst) :=
      inferInstanceAs (Subsingleton (ZerothHomotopy unitInterval))
    rw [Preadditive.sub_comp, pointHomologyClass_naturality, pointHomologyClass_naturality]
    dsimp only [pointHomologyClass]
    rw [Subsingleton.elim (ZerothHomotopy.mk ((P t).map q)) (.mk ((P t).map p)), sub_self]
  let leg (z : ZerothHomotopy (P t).snd) : G ⟶ G := if z = .mk q then 𝟙 _ else 0
  let ε := ((P t).snd.singularHomology₀Iso G).hom ≫ Sigma.desc leg
  have val (y : (P t).snd) : pointHomologyClass G (P t).snd y ≫ ε = leg (.mk y) := by
    dsimp only [pointHomologyClass, ε]; rw [Category.assoc, Iso.inv_hom_id_assoc, Sigma.ι_comp_desc]
  have hε : d ≫ ε = 𝟙 G := by
    rw [Preadditive.sub_comp, val, val, show leg (.mk q) = 𝟙 _ from ite_eq_left rfl,
      show leg (.mk p) = 0 from ite_eq_right sep, sub_zero]
  have ex := (singularPairShortComplex_shortExact _ G (P t)).homology_exact₁ 1 0 (by simp)
  obtain ⟨a, ha⟩ := (ShortComplex.ab_exact_iff _).mp ex (d (1 : G))
    (ConcreteCategory.congr_hom hd 1)
  refine ⟨a, fun h => ?_⟩
  change (relativeSingularBoundary _ G 0).app (P t) a = d 1 at ha
  rw [h, map_zero] at ha
  have h10 := ConcreteCategory.congr_hom hε (1 : G)
  change ε (d 1) = 1 at h10
  have eq := (congrArg (fun y => ε y) ha).trans h10
  exact (by decide : (0 : G) ≠ 1) ((map_zero ε.hom).symm.trans eq)

-- This tests all points, not just a positive and a negative example.
example (t : unitInterval) : IsZero (H t) ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro h
    by_contra! hi
    obtain ⟨a, ha⟩ := interior_class t hi.1 hi.2
    exact ha ((AddCommGrpCat.subsingleton_of_isZero h).elim a 0)
  · rintro (rfl | rfl)
    · exact vanish_left G 1
    · exact vanish_right G 1

-- A disconnected half-plane patch. The inclusion is an equivalence even though the
-- punctured patch and the patch itself cannot both be contracted to a single point.
private abbrev Y := EuclideanHalfSpace 2
private abbrev tangent (z : Y) := z.val (1 : Fin 2)
private abbrev patch : Set Y := {z | tangent z ≠ 0}
private abbrev removed : Set Y := {z | z.val 0 = 0 ∧ 0 < tangent z}
private lemma tang_cont : Continuous tangent :=
  (PiLp.continuous_apply 2 _ (1 : Fin 2)).comp continuous_subtype_val
private lemma patch_open : IsOpen patch :=
  isOpen_compl_singleton.preimage tang_cont
private def facePt (a : ℝ) : Y := ⟨EuclideanSpace.single (1 : Fin 2) a, by
  simp [EuclideanSpace.single]⟩
private lemma tang_pt (a : ℝ) : tangent (facePt a) = a := by simp [tangent, facePt]

example : ¬IsPreconnected patch ∧ facePt 1 ∈ patch ∩ removed ∧
    ∃ h : ContinuousMap.HomotopyEquiv ↥(removedᶜ ∩ patch) patch, ∀ z, (h z).val = z.val := by
  refine ⟨?_, ⟨?_, ?_⟩, complementEquiv patch_open removed (fun _ h => h.1),
    complementEquiv_apply patch_open removed (fun _ h => h.1)⟩
  · intro hp
    have hm : facePt (-1) ∈ patch := by change tangent _ ≠ 0; rw [tang_pt]; norm_num
    have hp' : facePt 1 ∈ patch := by change tangent _ ≠ 0; rw [tang_pt]; norm_num
    have hh := hp.image tangent tang_cont.continuousOn
    have hz := hh.Icc_subset (mem_image_of_mem _ hm) (mem_image_of_mem _ hp')
    obtain ⟨z, hz', he⟩ := hz (show (0 : ℝ) ∈ Icc (tangent (facePt (-1))) (tangent (facePt 1)) by
      simp [tang_pt])
    exact hz' he
  · change tangent _ ≠ 0; rw [tang_pt]; norm_num
  · change (facePt 1).val 0 = 0 ∧ 0 < tangent (facePt 1)
    rw [tang_pt]; exact ⟨by simp [facePt], zero_lt_one⟩
