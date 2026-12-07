/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.GlueData
public import Mathlib.Algebra.Group.Fin.Basic

/-!
# Three properly overlapping charts with different local labels

The charts have three points each. The two common points have local labels `(0, 1)` in
chart `0`, `(1, 2)` in chart `1`, and `(2, 0)` in chart `2`. Every pairwise overlap has
exactly these two points, so all pairwise overlaps are proper and the triple overlap is
nonempty. The remaining point in each chart is private to that chart.

Transition maps preserve the common-point index in `Fin 2`. The triple transition is an
actual pullback lift; no pairwise-distinct triple case is eliminated.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.CategoryTheory.GlueData.ThreeCharts

/-- The two-point common overlap embeds in chart `i : Fin 3` as `a ↦ a.castSucc + i`.
Thus its images in charts `0`, `1`, `2` are `(0, 1)`, `(1, 2)`, `(2, 0)`, respectively. -/
def chartMap (i : Fin 3) : Fin 2 ⟶ Fin 3 :=
  TypeCat.ofHom (fun a ↦ a.castSucc + i)

/-- Each `chartMap i : Fin 2 ⟶ Fin 3` is monic: cyclic relabelling preserves the
injectivity of the proper two-point inclusion `Fin.castSucc`. -/
instance chartMap_mono (i : Fin 3) : Mono (chartMap i) := by
  rw [mono_iff_injective]
  intro a b h
  exact Fin.castSucc_injective 2 (add_right_cancel h)

/-- Off-diagonal gluing data for three three-point charts with two-point overlaps.
The maps into chart `i` are `chartMap i`; transitions on `Fin 2` are identities.
For distinct `i, j, k`, the triple transition lifts the first pullback projection
into both target legs. Monicity makes the two source legs agree and proves the cocycle. -/
def core : GlueData' (Type 0) where
  J := Fin 3
  U _ := Fin 3
  V _ _ _ := Fin 2
  f i _ _ := chartMap i
  t _ _ _ := 𝟙 _
  t_inv := by intro i j hij; simp
  t' i j k _ _ _ :=
    pullback.lift (pullback.fst (chartMap i) (chartMap i))
      (pullback.fst (chartMap i) (chartMap i)) rfl
  t_fac := by intro i j k hij hik hjk; simp
  cocycle := by
    intro i j k hij hik hjk
    apply pullback.hom_ext <;> simp [fst_eq_snd_of_mono_eq]

open scoped Classical in
/-- The full ordinary gluing datum obtained from `core` by Mathlib's diagonal
construction, with index type `Fin 3`, chart types `Fin 3`, diagonal overlaps `Fin 3`
and off-diagonal overlaps `Fin 2`. Its transitions and cocycle proofs are Mathlib's
completion of the supplied nonempty triple-overlap data. -/
abbrev datum : GlueData (Type 0) where
  J := Fin 3
  U _ := Fin 3
  V ij := @dite (Type 0) (ij.1 = ij.2) (Classical.propDecidable _) (fun _ ↦ Fin 3)
    (fun _ ↦ Fin 2)
  f i j := core.f' i j
  f_mono i j := (GlueData.ofGlueData' core).f_mono i j
  f_hasPullback i j k := (GlueData.ofGlueData' core).f_hasPullback i j k
  f_id i := (GlueData.ofGlueData' core).f_id i
  t i j := (GlueData.ofGlueData' core).t i j
  t_id i := (GlueData.ofGlueData' core).t_id i
  t' i j k := (GlueData.ofGlueData' core).t' i j k
  t_fac i j k := (GlueData.ofGlueData' core).t_fac i j k
  cocycle i j k := (GlueData.ofGlueData' core).cocycle i j k

end MathlibExtTest.CategoryTheory.GlueData.ThreeCharts
