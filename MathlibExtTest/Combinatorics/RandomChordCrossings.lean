/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.RandomChordCrossings

/-! # Examples of counts for uniformly placed chords -/

open MathlibExt.Combinatorics.RandomChordCrossings

-- Four ordered points have three matchings; eight of the 24 labeled placements cross.
private theorem eight_crossing_placements : (∑ σ : Fin 2 × Bool ≃ Fin 4,
    if Interleaved (placedChord σ 0) (placedChord σ 1) then 1 else 0) = 8 := by
  have h := three_mul_crossing_placements (0 : Fin 2) 1 (by decide)
  let e : Fin 2 × Bool ≃ Fin 4 := Fintype.equivOfCardEq (by decide)
  change 3 * (∑ σ : Fin 2 × Bool ≃ Fin 4,
    if Interleaved (placedChord σ 0) (placedChord σ 1) then 1 else 0) = Fintype.card _ at h
  rw [Fintype.card_equiv e] at h
  change 3 * _ = 24 at h
  omega

-- Three chords have mean one crossing: in aggregate there are 720 crossings in 720 placements.
private theorem total_crossings_three :
    (∑ σ : Fin 3 × Bool ≃ Fin (2 * 3), (crossingGraph (placedChord σ)).edgeFinset.card) = 720 := by
  have h := three_mul_total_crossings 3
  let e : Fin 3 × Bool ≃ Fin (2 * 3) := Fintype.equivOfCardEq (by decide)
  rw [Fintype.card_equiv e] at h
  change 3 * _ = 720 * 3 at h
  omega

-- This weight depends on the label of an endpoint: reversing the third chord can change it.
private theorem weighted_by_labeled_endpoint : 3 * (∑ σ : Fin 3 × Bool ≃ Fin (2 * 3),
    if Interleaved (placedChord σ 0) (placedChord σ 1) then (σ (2, false)).val else 0) =
    ∑ σ : Fin 3 × Bool ≃ Fin (2 * 3), (σ (2, false)).val := by
  apply three_mul_weighted_crossing_sum (k := 3) 0 1 (by decide) (fun σ => (σ (2, false)).val)
  exact fun _ _ h => congrArg Fin.val (h 2 (by decide) (by decide) false)
