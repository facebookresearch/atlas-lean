/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ProgressionFreeExactSum

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

-- The same palette serves all targets satisfying the range bound.
example {r D : ℕ} (hD : 0 < D) : ∃ C : ℕ → (Fin r → Bool) × Fin (r*D^2+1),
    ∀ N x y z : ℕ, 5*N < (2*D)^r → x ≤ N → y ≤ N → z ≤ N →
      ((C (3*N+y-z) = C (4*N-x-2*z) ∧ C (3*N+y-z) = C (2*N+x+2*y)) ↔ x+y+z=N) := by
  obtain ⟨C,_,ok⟩ := progression_free_exact_sum r D hD
  exact ⟨C,ok⟩
