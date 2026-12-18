/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.LongCodeFolded

/-!
# Tests for the long code and folded tables

Small cubes: the long code is the dictator table, which is folded and has the single nonzero
Fourier coefficient at the singleton of its coordinate; a constant table and the parity of two
coordinates are not folded, the parity of three coordinates is; two long codes differ on half of
the cube.
-/

@[expose] public section

namespace Cslib.LongCodeFoldedWanted.Tests

open BooleanCube

-- The long code of a coordinate is its dictator table.
example : (longCodeFolded 3).longCode 1 = fun g => g 1 := rfl

-- Folded tables: long codes and the parity of an odd number of coordinates, not a constant table
-- nor the parity of two coordinates.
example : IsFolded 3 ((longCodeFolded 3).longCode 2) := (longCodeFolded 3).longCode_folded 2
example : IsFolded 3 fun g => xor (xor (g 0) (g 1)) (g 2) := by decide
example : ¬ IsFolded 1 fun _ => true := by decide
example : ¬ IsFolded 2 fun g => xor (g 0) (g 1) := by decide

-- Distinct long codes differ on exactly half of the cube: four of the eight points of the cube of
-- dimension three, by the specification and by direct count.
example : ((Finset.univ.filter (fun g : BoolCube 3 => g 0 ≠ g 1)).card : ℝ) /
    (Fintype.card (BoolCube 3) : ℝ) = 1 / 2 := (longCodeFolded 3).longCode_dist 0 1 (by decide)
example : (Finset.univ.filter (fun g : BoolCube 3 => g 0 ≠ g 1)).card = 4 := by decide

-- The Fourier expansion of the long code of `a` is the character `χ_{a}`: the coefficient at `{a}`
-- is `1`, and the coefficient at the empty set (an even set) vanishes because the table is folded.
example : boolFourierCoeff 3 (fun x => cubeVal ((longCodeFolded 3).longCode 1 x)) {1} = 1 := by
  have : (fun x : BoolCube 3 => cubeVal ((longCodeFolded 3).longCode 1 x)) = cubeChi 3 {1} := by
    funext x
    simp [longCodeFolded]
  rw [this]
  exact boolFourierCoeff_cubeChi_self 3 {1}

example : boolFourierCoeff 3 (fun x => cubeVal ((longCodeFolded 3).longCode 1 x)) ∅ = 0 :=
  (longCodeFolded 3).folded_fourier_odd _ ((longCodeFolded 3).longCode_folded 1) ∅ (by decide)

-- The parity of three coordinates is folded, so its coefficient at the pair `{0, 1}` vanishes.
example : boolFourierCoeff 3 (fun x => cubeVal (xor (xor (x 0) (x 1)) (x 2))) {0, 1} = 0 :=
  boolFourierCoeff_eq_zero_of_isFolded 3 _ (by decide) {0, 1} (by decide)

-- The Hadamard identity: in `ZMod 2` the long code of `a` is the inner product with `e_a`.
example : (if (longCodeFolded 2).longCode 1 ![true, false] then (1 : ZMod 2) else 0) =
    ∑ i : Fin 2, (Pi.single (1 : Fin 2) 1 : Fin 2 → ZMod 2) i *
      (if ![true, false] i then 1 else 0) :=
  (longCodeFolded 2).longCode_hadamard 1 ![true, false]

end Cslib.LongCodeFoldedWanted.Tests
