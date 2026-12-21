/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.UnsignedBridgeLeakageResonance
import Mathlib.Tactic

-- Propagate signed endpoint counts, with ticket weights for the four
-- increments. Actual leakage ratios of these walks agree through three
-- horizons on different affine meters, but not through four.
example :
    let counts := fun (a b c d : ℕ) (n : ℕ) => Nat.rec (fun j : ℤ => if j=0 then 1 else 0)
      (fun _ f j => a*f (j+1)+b*f j+c*f (j-1)+d*f (j-2)) n
    let odds := fun (f : ℤ → ℕ) => ((f (-1)+f 1 : ℕ):ℚ)/(f 0:ℚ)
    let A := fun n => odds (counts 3 3 2 1 n)
    let B := fun n => 18/13+(2/13)*odds (counts 3 6 8 8 n)
    A 1=B 1 ∧ A 2=B 2 ∧ A 3=B 3 ∧ A 4≠B 4 := by
  intro counts odds A B
  have a1n : counts 3 3 2 1 1 (-1)+counts 3 3 2 1 1 1=5 := by decide
  have a1d : counts 3 3 2 1 1 0=3 := by decide
  have a2n : counts 3 3 2 1 2 (-1)+counts 3 3 2 1 2 1=36 := by decide
  have a2d : counts 3 3 2 1 2 0=21 := by decide
  have a3n : counts 3 3 2 1 3 (-1)+counts 3 3 2 1 3 1=279 := by decide
  have a3d : counts 3 3 2 1 3 0=162 := by decide
  have a4n : counts 3 3 2 1 4 (-1)+counts 3 3 2 1 4 1=2268 := by decide
  have a4d : counts 3 3 2 1 4 0=1269 := by decide
  have b1n : counts 3 6 8 8 1 (-1)+counts 3 6 8 8 1 1=11 := by decide
  have b1d : counts 3 6 8 8 1 0=6 := by decide
  have b2n : counts 3 6 8 8 2 (-1)+counts 3 6 8 8 2 1=180 := by decide
  have b2d : counts 3 6 8 8 2 0=84 := by decide
  have b3n : counts 3 6 8 8 3 (-1)+counts 3 6 8 8 3 1=2844 := by decide
  have b3d : counts 3 6 8 8 3 0=1296 := by decide
  have b4n : counts 3 6 8 8 4 (-1)+counts 3 6 8 8 4 1=46656 := by decide
  have b4d : counts 3 6 8 8 4 0=20304 := by decide
  dsimp only [A,B,odds]; rw [a1n,a1d,a2n,a2d,a3n,a3d,a4n,a4d,
    b1n,b1d,b2n,b2d,b3n,b3d,b4n,b4d]; norm_num
