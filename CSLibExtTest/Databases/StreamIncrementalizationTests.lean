/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.StreamIncrementalization

/-!
# Tests for incremental view maintenance as stream calculus

Integration of the constant stream `1` over `ℤ` counts, differentiation undoes integration, and
the delay is its own incremental version.
-/

open Cslib.Databases.Stream

namespace CSLibExtTest.Databases.StreamIncrementalizationTests

example : integrate (fun _ => (1 : ℤ)) 2 = 3 := by decide

example (s : ℕ → ℤ) : differentiate (integrate s) = s :=
  ((incremental_rules (B := ℤ) (C := ℤ)).1.1 s).1

example : incremental (delay (A := ℤ)) = delay := by
  refine (incremental_rules (A := ℤ) (B := ℤ) (C := ℤ)).2.2.1 _ ⟨fun s s' => ?_, fun _ => rfl⟩
  funext t
  cases t with
  | zero => simp [delay]
  | succ t => rfl

end CSLibExtTest.Databases.StreamIncrementalizationTests
