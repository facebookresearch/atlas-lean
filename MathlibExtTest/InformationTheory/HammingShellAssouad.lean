/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.HammingShellAssouad

-- Radius one: the minimum confusion probability between neighbors bounds the bit error itself.
example (k : ℕ) (p : PMF (Fin (k+1) → Bool))
    (W : (Fin (k+1) → Bool) → PMF (Fin (k+1) → Bool)) :
    sInf {z : ℝ | ∃ x y, hammingDist x y = 1 ∧ z = (W x y).toReal} ≤
      (∑ x, (p x).toReal * ∑ y, (W x y).toReal * hammingDist x y) / (k+1) := by
  simpa using (InformationTheory.hamming_shell_bitError_lower k 0 (Nat.zero_le _) p W).2
