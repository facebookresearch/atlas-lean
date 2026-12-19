/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic

/-!
# Finite infinitesimal tuples in filtered colimits

For a fixed arity and order, a tuple in a filtered colimit of commutative rings whose words
of the prescribed length all vanish has a representative at one stage where all those
words vanish. Two finite tuples with equal images agree at a single common refinement.
-/

public section

open CategoryTheory Limits

namespace CommRingCat.FilteredColimit

universe u v w

variable {J : Type u} [Category.{v} J] [IsFiltered J] {F : J ⥤ CommRingCat.{w}}
  [PreservesColimit F (forget CommRingCat.{w})] {c : Cocone F} (hc : IsColimit c)

include hc

private theorem refine_same_stage {ι : Type*} [Finite ι] {j : J} (x y : ι → F.obj j)
    (h : ∀ a, c.ι.app j (x a) = c.ι.app j (y a)) :
    ∃ (k : J) (f : j ⟶ k), ∀ a, F.map f (x a) = F.map f (y a) := by
  classical
  let hc' := isColimitOfPreserves (forget CommRingCat.{w}) hc
  choose k f hf using fun a ↦
    (Types.FilteredColimit.isColimit_eq_iff' hc' (x a) (y a)).mp (h a)
  obtain ⟨l, p, q, hq⟩ := IsFiltered.wideSpan f
  refine ⟨l, p, fun a ↦ ?_⟩
  have hfa : F.map (f a) (x a) = F.map (f a) (y a) := hf a
  simpa only [← CommRingCat.comp_apply, ← F.map_comp, hq a] using
    congrArg (fun z : F.obj (k a) ↦ F.map (q a) z) hfa

/-- A finite tuple in a filtered colimit whose words of length `order + 1` all vanish
has a representative at one stage satisfying every one of the word equations there.
The same colimit leg maps all coordinates of the representative to the given tuple. -/
theorem exists_stage_wordVanishingTuple (order n : ℕ) (x : Fin n → c.pt)
    (hx : ∀ word : Fin (order + 1) → Fin n, (∏ i, x (word i)) = 0) :
    ∃ (j : J) (y : Fin n → F.obj j), (∀ i, c.ι.app j (y i) = x i) ∧
      ∀ word : Fin (order + 1) → Fin n, (∏ i, y (word i)) = 0 := by
  classical
  choose stage value hvalue using fun i ↦ Concrete.isColimit_exists_rep F hc (x i)
  obtain ⟨j, hj⟩ := IsFiltered.sup_objs_exists (Finset.univ.image stage)
  let f (i : Fin n) : stage i ⟶ j := (hj (Finset.mem_image_of_mem stage (Finset.mem_univ i))).some
  let a (i : Fin n) : F.obj j := F.map (f i) (value i)
  have ha (i : Fin n) : c.ι.app j (a i) = x i :=
    (congrArg (fun m : F.obj (stage i) ⟶ c.pt ↦ m (value i)) (c.w (f i))).trans (hvalue i)
  have hword (word : Fin (order + 1) → Fin n) :
      c.ι.app j (∏ i, a (word i)) = c.ι.app j (0 : F.obj j) := by
    calc
      c.ι.app j (∏ i, a (word i)) = ∏ i, c.ι.app j (a (word i)) :=
        map_prod (c.ι.app j).hom _ _
      _ = 0 := by simpa only [ha] using hx word
      _ = c.ι.app j 0 := (map_zero (c.ι.app j).hom).symm
  obtain ⟨k, g, hg⟩ := refine_same_stage hc _ _ hword
  refine ⟨k, fun i ↦ F.map g (a i), ?_, ?_⟩
  · intro i
    exact (congrArg (fun m : F.obj j ⟶ c.pt ↦ m (a i)) (c.w g)).trans (ha i)
  · intro word
    exact (map_prod (F.map g).hom _ _).symm.trans ((hg word).trans (map_zero (F.map g).hom))

/-- Two stage tuples with a finite coordinate set have equal images in the filtered colimit
exactly when there is one common refinement at which every corresponding entry agrees. -/
theorem stage_tuple_eq_iff_exists_refinement {ι : Type*} [Finite ι] {i j : J}
    (x : ι → F.obj i) (y : ι → F.obj j) :
    (∀ a, c.ι.app i (x a) = c.ι.app j (y a)) ↔
      ∃ (k : J) (f : i ⟶ k) (g : j ⟶ k), ∀ a, F.map f (x a) = F.map g (y a) := by
  constructor
  · intro h
    obtain ⟨m, f, g, _⟩ := IsFilteredOrEmpty.cocone_objs i j
    have h' (a : ι) : c.ι.app m (F.map f (x a)) = c.ι.app m (F.map g (y a)) :=
      (congrArg (fun q : F.obj i ⟶ c.pt ↦ q (x a)) (c.w f)).trans
        ((h a).trans (congrArg (fun q : F.obj j ⟶ c.pt ↦ q (y a)) (c.w g)).symm)
    obtain ⟨k, p, hp⟩ := refine_same_stage hc _ _ h'
    refine ⟨k, f ≫ p, g ≫ p, fun a ↦ ?_⟩
    simpa only [F.map_comp, CommRingCat.comp_apply] using hp a
  · rintro ⟨k, f, g, h⟩ a
    exact Concrete.isColimit_rep_eq_of_exists F (x a) (y a) ⟨k, f, g, h a⟩

end CommRingCat.FilteredColimit
