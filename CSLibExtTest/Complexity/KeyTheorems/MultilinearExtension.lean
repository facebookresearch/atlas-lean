/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.MultilinearExtension
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.NormNum

/-!
# Tests for the multilinear extension of a Boolean function

* The extension of the constant `false` is `0` everywhere.
* On `{0, 1} ^ 0` the extension of the constant `true` is `1`.
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.Algebrization

example {n : ℕ} (x : Fin n → ℚ) : multilinearExt (fun _ => false) x = 0 := by
  simp [multilinearExt]

example (x : Fin 0 → ℚ) : multilinearExt (fun _ => true) x = 1 := by
  simp [multilinearExt]

end MetaMathlibExt.Complexity.KeyTheorems.Algebrization
