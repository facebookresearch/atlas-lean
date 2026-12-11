/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.CountingReach
meta import CSLibExt.Complexity.CountingReach

/-! # Read-once certificate and rejection tests -/

open Cslib.Complexity.CountingReach

private abbrev Tape := List (Option (Fin 2))
-- Certify exactly vertex zero. Padding steps keep the selected witness at its source.
private def sweepWord (d : ℕ) : Tape :=
  [some 0] ++ List.replicate (d+1) none ++ List.replicate (d+2) none ++ [none]
private def good : Tape :=
  (sweepWord 0 ++ sweepWord 0 ++ [none]) ++ (sweepWord 1 ++ sweepWord 1 ++ [none]) ++ sweepWord 2

#guard good.length == 35
#guard verify (fun _ _ => false) 0 1 good
#guard verify (fun i j => i == 1 && j == 0) 0 1 good
#guard !(verify (fun i j => i == 0 && j == 1) 0 1 good)
#guard !(verify (fun _ _ => false) 0 0 good)
#guard !(verify (fun _ _ => false) 0 1 (good ++ [none]))
#guard !(verify (n := 2) (fun _ _ => false) 0 1 (List.replicate 35 none))

example {n} (E : Fin n → Fin n → Bool) (s : Fin n) : ¬∃ w, verify E s s w = true := by
  rw [exists_certificate_iff]; exact fun h => h .refl
