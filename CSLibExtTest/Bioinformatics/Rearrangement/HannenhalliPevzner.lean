/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.HannenhalliPevzner
public meta import CSLibExt.Bioinformatics.Rearrangement.HannenhalliPevzner

/-!
# Hannenhalli–Pevzner duality tests

Concrete values of the unsigned image, the cycle step, the reflection of a reversal, and the
reversal distance of small signed permutations against the duality formula, for
`CSLibExt.Bioinformatics.Rearrangement.HannenhalliPevzner`.
-/

namespace CSLibExtTest.Bioinformatics.Rearrangement

open Cslib.Bioinformatics.Rearrangement.SortingByReversals
open Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner
open WantedExt.Biology.ComputationalBiology.HannenhalliPevznerWanted

/-- The reflection of the interval `3..6`. -/
example : rv 3 6 4 = 5 := by decide
example : rv 3 6 3 = 6 := by decide
example : rv 3 6 7 = 7 := by decide
example : rv 3 6 2 = 2 := by decide

/-- The black matching pairs `2s` with `2s + 1`. -/
example : blk 4 = 5 ∧ blk 5 = 4 := by decide

/-- The unsigned image of `[-2, -1]`. -/
example : image 2 [-2, -1] = [0, 4, 3, 2, 1, 5] := by decide

/-- The cycle step of `[-1]`: the image is `[0, 2, 1, 3]`, so the black edge at `0` leads to the
position `1` holding the value `2`, whose gray partner `3` is at position `3`. -/
example : cycleStep 1 [-1] 0 = 3 := by decide

/-- The gray edge through a position. -/
example : gray 1 [-1] 0 = 2 := by decide

/-- Signed permutations are valid. -/
example : SValid 2 [-2, -1] := by unfold SValid; decide
example : SValid 1 [-1] := by unfold SValid; decide

/-- A reversal changes the number of orbits by `+2`, `0` or `-2`: here the single reversal of
`[-1]` produces the identity, whose cycle step has `4` fixed positions. -/
example : srevBlock [-1] 0 0 = [1] := by decide

example (h : SValid 1 [-1]) : sdist 1 [-1] h = 1 := by
  have hb : sbreaks 1 [-1] = 2 := by decide
  have hle := sb_le_two_mul_sdist 1 [-1] h
  rw [hb] at hle
  have hwit : SSortableIn 1 1 [-1] :=
    SSortableIn.step 0 1 [-1] 0 0 (le_refl 0) (by decide) (SSortableIn.done 1)
  have hup : sdist 1 [-1] h ≤ 1 := Nat.find_min' (ssortable 1 [-1] h) hwit
  omega

/-- **The duality formula for `[-2, -1]`**: the reversal distance is `1`, so the breakpoint
formula evaluates to `1`. -/
example (h : SValid 2 [-2, -1]) : sdist 2 [-2, -1] h = 1 := by
  have hb : sbreaks 2 [-2, -1] = 2 := by decide
  have hle := sb_le_two_mul_sdist 2 [-2, -1] h
  rw [hb] at hle
  have hwit : SSortableIn 1 2 [-2, -1] :=
    SSortableIn.step 0 2 [-2, -1] 0 1 (by decide) (by decide) (SSortableIn.done 2)
  have hup : sdist 2 [-2, -1] h ≤ 1 := Nat.find_min' (ssortable 2 [-2, -1] h) hwit
  omega

open Classical in
example (h : SValid 2 [-2, -1]) (hd : sdist 2 [-2, -1] h = 1) :
    (sbreaks 2 [-2, -1] : ℤ) - cycles 2 [-2, -1] + hurdles 2 [-2, -1] +
      (if IsFortress 2 [-2, -1] then 1 else 0) = 1 := by
  rw [← sdist_eq 2 h, hd]
  rfl

/-- The lower bound: sorting by `k` reversals needs `Φ ≤ k`. -/
example (h : SValid 2 [-2, -1]) : Phi 2 [-2, -1] ≤ 1 := by
  have hwit : SSortableIn 1 2 [-2, -1] :=
    SSortableIn.step 0 2 [-2, -1] 0 1 (by decide) (by decide) (SSortableIn.done 2)
  exact_mod_cast phi_le_of_sortable hwit h

/-- The upper bound: a non-identity permutation has a reversal lowering `Φ`. -/
example (h : SValid 2 [-2, -1]) :
    ∃ i j, i ≤ j ∧ j < 2 ∧ Phi 2 (srevBlock [-2, -1] i j) + 1 ≤ Phi 2 [-2, -1] :=
  exists_descent h (by decide)

/-- Every signed permutation sorts in `Φ` reversals. -/
example (h : SValid 1 [-1]) : ∃ k ≤ (Phi 1 [-1]).toNat, SSortableIn k 1 [-1] :=
  sortable_phi _ 1 [-1] h (Int.toNat_of_nonneg (phi_nonneg h)).symm

#print axioms WantedExt.Biology.ComputationalBiology.HannenhalliPevznerWanted.sdist_eq
#print axioms phi_le_of_sortable
#print axioms exists_descent

end CSLibExtTest.Bioinformatics.Rearrangement
