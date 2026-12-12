/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.RelativeShiftDilationTruncation
import Mathlib.Tactic.NormNum

/-! # Tests for the relative shift, dilation and truncation

On the identity function with `(Di, Ai) = (2, 1)` and `(Dj, Aj) = (1, 0)`, so the
relative dilation is `2` and the relative shift is `1`:

* with `Si = 1/2 > Sj = 1/4` the relative truncation is `S = 1/3`: at `φ = 3` the
  common value is `1`, at `φ = 0` it is `0`;
* with `Si = 1/4 < Sj = 1/2` the reverse relative parameters are `D' = 1/2`,
  `A' = -1/2` and `S' = 1/3`: at `φ = 1` the common value is `1`, at `φ = 0` it
  is `0`.
-/

open WantedExt.Economics.RelativeShiftDilationTruncationWanted

namespace DomainsTest.Economics.RelativeShiftDilationTruncation

/-- Case `Si > Sj`: the relative equation on the identity function. -/
example : shiftDilateTruncate (fun x => x) 2 1 (1 / 2)
    = shiftDilateTruncate (shiftDilateTruncate (fun x => x) 1 0 (1 / 4))
        (2 / 1) (1 - 2 / 1 * 0) ((1 / 2 - 1 / 4) / (1 - 1 / 4)) :=
  (relativeShiftDilationTruncation (fun x => x) 2 1 (1 / 2) 1 0 (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).1 (by norm_num)

/-- Case `Si < Sj`: the reverse relative equation on the identity function. -/
example : shiftDilateTruncate (fun x => x) 1 0 (1 / 2)
    = shiftDilateTruncate (shiftDilateTruncate (fun x => x) 2 1 (1 / 4))
        (1 / (2 / 1)) (-(1 - 2 / 1 * 0) / (2 / 1))
        (-((1 / 4 - 1 / 2) / (1 - 1 / 2)) / (1 - (1 / 4 - 1 / 2) / (1 - 1 / 2))) :=
  (relativeShiftDilationTruncation (fun x => x) 2 1 (1 / 4) 1 0 (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).2 (by norm_num)

/-- Case `Si > Sj`, nonzero point: at `φ = 3` the common value is `1`. -/
example : shiftDilateTruncate (fun x => x) 2 1 (1 / 2) 3 = 1 := by
  have heq : shiftDilateTruncate (fun x => x) 2 1 (1 / 2)
      = shiftDilateTruncate (shiftDilateTruncate (fun x => x) 1 0 (1 / 4))
          (2 / 1) (1 - 2 / 1 * 0) ((1 / 2 - 1 / 4) / (1 - 1 / 4)) :=
    (relativeShiftDilationTruncation (fun x => x) 2 1 (1 / 2) 1 0 (1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).1 (by norm_num)
  rw [heq]
  simp only [shiftDilateTruncate]
  norm_num

/-- Case `Si > Sj`, zero point: at `φ = 0` the common value is `0`. -/
example : shiftDilateTruncate (fun x => x) 2 1 (1 / 2) 0 = 0 := by
  have heq : shiftDilateTruncate (fun x => x) 2 1 (1 / 2)
      = shiftDilateTruncate (shiftDilateTruncate (fun x => x) 1 0 (1 / 4))
          (2 / 1) (1 - 2 / 1 * 0) ((1 / 2 - 1 / 4) / (1 - 1 / 4)) :=
    (relativeShiftDilationTruncation (fun x => x) 2 1 (1 / 2) 1 0 (1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).1 (by norm_num)
  rw [heq]
  simp only [shiftDilateTruncate]
  norm_num

/-- Case `Si < Sj`, nonzero point: at `φ = 1` the common value is `1`. -/
example : shiftDilateTruncate (fun x => x) 1 0 (1 / 2) 1 = 1 := by
  have heq : shiftDilateTruncate (fun x => x) 1 0 (1 / 2)
      = shiftDilateTruncate (shiftDilateTruncate (fun x => x) 2 1 (1 / 4))
          (1 / (2 / 1)) (-(1 - 2 / 1 * 0) / (2 / 1))
          (-((1 / 4 - 1 / 2) / (1 - 1 / 2)) / (1 - (1 / 4 - 1 / 2) / (1 - 1 / 2))) :=
    (relativeShiftDilationTruncation (fun x => x) 2 1 (1 / 4) 1 0 (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).2 (by norm_num)
  rw [heq]
  simp only [shiftDilateTruncate]
  norm_num

/-- Case `Si < Sj`, zero point: at `φ = 0` the common value is `0`. -/
example : shiftDilateTruncate (fun x => x) 1 0 (1 / 2) 0 = 0 := by
  have heq : shiftDilateTruncate (fun x => x) 1 0 (1 / 2)
      = shiftDilateTruncate (shiftDilateTruncate (fun x => x) 2 1 (1 / 4))
          (1 / (2 / 1)) (-(1 - 2 / 1 * 0) / (2 / 1))
          (-((1 / 4 - 1 / 2) / (1 - 1 / 2)) / (1 - (1 / 4 - 1 / 2) / (1 - 1 / 2))) :=
    (relativeShiftDilationTruncation (fun x => x) 2 1 (1 / 4) 1 0 (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).2 (by norm_num)
  rw [heq]
  simp only [shiftDilateTruncate]
  norm_num

end DomainsTest.Economics.RelativeShiftDilationTruncation
