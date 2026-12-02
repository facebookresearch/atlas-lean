/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LeonardoPAuxiliaryConvolution
import Mathlib.Tactic.Ring

namespace MathlibExt.NumberTheory.LeonardoPWanted

-- The constant recurrence yields a companion-system partition identity, including negative indices.
example (p : ℕ) (hp : 2 ≤ p) (n : ℕ) (hn : 1 ≤ n) :
    seqAZ p ((n : ℤ) + 1) +
        ∑ i ∈ Finset.Icc 1 (p - 1), seqBZ p ((n : ℤ) - p + i + 1) -
        ∑ i ∈ Finset.range (p + 1), seqAZ p ((n : ℤ) - p + i) = 1 := by
  have h := h_add_eq p hp (fun _ => 1) (by intro n; ring) 1 n (by decide) hn
  simpa using h.symm

-- Specializing to A itself tests the backward continuation used in the last sum.
example : seqAZ 2 2 = 1 := by
  have h := h_add_eq 2 (by decide) (seqAZ 2) (seqAZ_rec 2 (by decide))
    1 1 (by decide) (by decide)
  apply h.trans
  decide +kernel

#print axioms h_add_eq

end MathlibExt.NumberTheory.LeonardoPWanted
