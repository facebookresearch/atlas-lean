/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.LongRectangleGeometry
public import PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.TorusSquareCrossingCover

/-!
# Torus windings and long-rectangle covers

Relates vertical windings on the discrete torus to crossings of the periodic long rectangles,
through the planar pullback of torus configurations.

## i. Overview

The planar pullback of a torus configuration is periodic and injective. A vertical winding of the
torus cannot be read off a single period square (`torusSquareHorizontalCrossing_period_false`).
The planar lift of the thin-crossing set is contained in the long-rectangle union
(`bdcTorusThinCrossing_planarLift_subset_longRectangleUnion`). There is no thin-cover
wrapper: a structure stating that every configuration in a set has a thin crossing would
be tautological as a cover hypothesis, since it is equivalent to the containment it is
meant to prove. `LongRectangleTranslationClosure` shows the translation-closure event at
`L = 8` is not covered by thin crossings.

## ii. Key results

- `torusPlanarPullback_injective`: the pullback is injective.
- `bdcTorusThinCrossing_planarLift_subset_longRectangleUnion`: the thin-crossing set lifts
  into the long-rectangle union.

## iii. Table of contents

- A. Periodicity of the planar pullback
- B. Windings and thin crossings

## iv. References

* V. Beffara, H. Duminil-Copin, *The self-dual point of the two-dimensional random-cluster model is
  critical for q ≥ 1*, Probab. Theory Related Fields 153 (2012).
-/

@[expose] public section

open SimpleGraph Set

namespace StatMech.BeffaraDC

open StatMech.Lattice
open StatMech.RSW.Box
open StatMech.Universality

/-! ## A. Periodicity of the planar pullback -/

@[simp] lemma torusReduceSite_add_period_x
    (L : ℕ) [Fact (2 < L)] (z : Site 2) :
    torusReduceSite L (z + ![(L : ℤ), 0]) = torusReduceSite L z := by
  apply Prod.ext <;> simp [torusReduceSite]

@[simp] lemma torusReduceSite_add_period_y
    (L : ℕ) [Fact (2 < L)] (z : Site 2) :
    torusReduceSite L (z + ![0, (L : ℤ)]) = torusReduceSite L z := by
  apply Prod.ext <;> simp [torusReduceSite]

/-- For `2 < L`, if `torusReduceSite L (z + v) = torusReduceSite L z` for every site `z`, then
  translating the planar pullback of any torus configuration `omega` by `v` leaves it unchanged. -/
private lemma torusPlanarPullback_translate_of_reduce_eq (L : ℕ) [Fact (2 < L)] {v : Site 2}
    (hv : ∀ z, torusReduceSite L (z + v) = torusReduceSite L z) (omega : TorusAmbientConfig L) :
    translateConfig v (torusPlanarPullback L omega) = torusPlanarPullback L omega := by
  have h : torusReduceSite L ∘ (fun z => z + v) = torusReduceSite L := funext hv
  funext e
  unfold translateConfig torusPlanarPullback
  rw [Sym2.map_map, h]

lemma torusPlanarPullback_translate_period_x
    (L : ℕ) [Fact (2 < L)] (omega : TorusAmbientConfig L) :
    translateConfig ![(L : ℤ), 0] (torusPlanarPullback L omega) =
      torusPlanarPullback L omega :=
  torusPlanarPullback_translate_of_reduce_eq L (torusReduceSite_add_period_x L) omega

lemma torusPlanarPullback_translate_period_y
    (L : ℕ) [Fact (2 < L)] (omega : TorusAmbientConfig L) :
    translateConfig ![0, (L : ℤ)] (torusPlanarPullback L omega) =
      torusPlanarPullback L omega :=
  torusPlanarPullback_translate_of_reduce_eq L (torusReduceSite_add_period_y L) omega

lemma torusPlanarPullback_injective (L : ℕ) [Fact (2 < L)] :
    Function.Injective (torusPlanarPullback L) := by
  intro omega eta h
  funext e
  obtain ⟨c, rfl⟩ := torusEdgeOfCode_surjective L e
  rcases c with ⟨⟨x, y⟩, o⟩
  cases o with
  | horizontal =>
      have heq := congrFun h
        s(![(x.val : ℤ), (y.val : ℤ)],
          ![(x.val : ℤ) + 1, (y.val : ℤ)])
      rw [torusPlanarPullback_horizontal,
        torusPlanarPullback_horizontal] at heq
      simpa [torusEdgeOfCode] using heq
  | vertical =>
      have heq := congrFun h
        s(![(x.val : ℤ), (y.val : ℤ)],
          ![(x.val : ℤ), (y.val : ℤ) + 1])
      rw [torusPlanarPullback_vertical,
        torusPlanarPullback_vertical] at heq
      simpa [torusEdgeOfCode] using heq

/-! ## B. Windings and thin crossings -/

/-- The event that the torus configuration `omega` has a vertical winding: some site is connected
  in the planar pullback to its translate by one vertical period `(0, L)`. -/
def bdcTorusVerticalWinding (L : ℕ) [Fact (2 < L)]
    (omega : TorusAmbientConfig L) : Prop :=
  ∃ x : Site 2,
    Connected 2 (torusPlanarPullback L omega) x
      (x + ![0, (L : ℤ)])

lemma bdcTorusVerticalWinding_projects_to_closed_torus
    (L : ℕ) [Fact (2 < L)] (omega : TorusAmbientConfig L)
    (h : bdcTorusVerticalWinding L omega) :
    ∃ x y : Site 2,
      Connected 2 (torusPlanarPullback L omega) x y ∧
      torusReduceSite L x = torusReduceSite L y ∧ x ≠ y := by
  obtain ⟨x, hx⟩ := h
  refine ⟨x, x + ![0, (L : ℤ)], hx, ?_, ?_⟩
  · exact (torusReduceSite_add_period_y L x).symm
  · intro heq
    have hcoord := congrFun heq 1
    simp at hcoord
    have hL : (0 : ℤ) < L := by
      exact_mod_cast (show 0 < L by have := (Fact.out : 2 < L); omega)
    omega

lemma torusSquareHorizontalCrossing_period_false
    (L : ℕ) [Fact (2 < L)] (omega : TorusAmbientConfig L) :
    ¬ torusSquareHorizontalCrossing L L omega := by
  rintro ⟨x, y, hx, hy, hx0, hyL, hconn⟩
  have hlt := ZMod.val_lt y.1
  omega

lemma bdcTorusVerticalWinding_not_representable_by_periodSquare
    (L : ℕ) [Fact (2 < L)] (omega : TorusAmbientConfig L)
    (_h : bdcTorusVerticalWinding L omega) :
    ¬ torusSquareHorizontalCrossing L L omega :=
  torusSquareHorizontalCrossing_period_false L omega

/-- The event that some long-rectangle translate (`bdcLongRectangleEvent alpha n k` for some index
  `k`) is crossed vertically in the planar pullback of the torus configuration `omega`. -/
def bdcTorusThinCrossing (L alpha n : ℕ) [Fact (2 < L)]
    (omega : TorusAmbientConfig L) : Prop :=
  ∃ k : BdcLongRectangleIndex alpha,
    VerticalCrossing (torusPlanarPullback L omega)
      (bdcLongRectangleXOffset n k : ℤ)
      ((bdcLongRectangleXOffset n k : ℤ) + 2 * (n : ℤ))
      (bdcLongRectangleYOffset n k : ℤ)
      ((bdcLongRectangleYOffset n k : ℤ) +
        2 * (alpha : ℤ) * (n : ℤ))

/-- The finset of torus configurations `omega` with `bdcTorusThinCrossing L alpha n omega`: those
  whose planar pullback crosses some long-rectangle translate vertically. -/
noncomputable def bdcTorusThinCrossingEvent
    (L alpha n : ℕ) [Fact (2 < L)] : Finset (TorusAmbientConfig L) := by
  classical
  exact Finset.univ.filter (bdcTorusThinCrossing L alpha n)

@[simp] lemma mem_bdcTorusThinCrossingEvent
    (L alpha n : ℕ) [Fact (2 < L)] (omega : TorusAmbientConfig L) :
    omega ∈ bdcTorusThinCrossingEvent L alpha n ↔
      bdcTorusThinCrossing L alpha n omega := by
  classical
  simp [bdcTorusThinCrossingEvent]

lemma bdcTorusThinCrossing_iff_pullback_mem_union
    (L alpha n : ℕ) [Fact (2 < L)] (omega : TorusAmbientConfig L) :
    bdcTorusThinCrossing L alpha n omega ↔
      torusPlanarPullback L omega ∈ bdcLongRectangleUnion alpha n := by
  simp [bdcTorusThinCrossing, bdcLongRectangleUnion,
    bdcLongRectangleIndices, bdcLongRectangleEvent]

/-- The planar lift of a set of torus configurations: its image under the planar pullback. -/
noncomputable def bdcTorusPlanarLiftEvent (L : ℕ) [Fact (2 < L)]
    (A : Set (TorusAmbientConfig L)) :
    Set (ConfigSpace (Sym2 (Site 2))) :=
  torusPlanarPullback L '' A

lemma bdcTorusThinCrossing_planarLift_subset_longRectangleUnion
    (L alpha n : ℕ) [Fact (2 < L)] :
    bdcTorusPlanarLiftEvent L
        {omega | bdcTorusThinCrossing L alpha n omega} ⊆
      bdcLongRectangleUnion alpha n := by
  rintro eta ⟨omega, homega, rfl⟩
  exact (bdcTorusThinCrossing_iff_pullback_mem_union
    L alpha n omega).mp homega

end StatMech.BeffaraDC
