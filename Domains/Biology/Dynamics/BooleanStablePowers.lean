/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.FiniteTransformationPowers

/-!
# Stable powers of synchronous Boolean update rules

The synchronous model follows J. Kim, W. Lee and K.-H. Cho,
*Recursive Self-Composite Approach Towards Structural Understanding of Boolean Network*,
arXiv:2312.17344v1, §II.B, Definitions 1–2 and Theorems 1–3. The common-period statement
below distinguishes a multiple of all cycle lengths from the length of a longest cycle.
-/

public section

namespace Domains.Biology.Dynamics.BooleanStablePowers

open Function Set

/-- **Convergence of synchronous Boolean update rules.** On the `n`-bit cube, the powers of the
whole update first repeat at an index at most `2 ^ n`. At every subsequent phase their image is
exactly the fixed and cycling states. The least positive period is the LCM of those states'
least periods; a steady logic has period one, but need not be constant (for example the identity
update). -/
theorem boolean_stable_powers {n : ℕ} (update : (Fin n → Bool) → (Fin n → Bool)) :
    ∃ p ≤ 2 ^ n, let L := recurrentPeriod update
      IsLeast {k | ∃ q > 0, update^[k] = update^[k + q]} p ∧
      0 < L ∧
      (∀ r, update^[p + r] = update^[p + r + L] ∧ range update^[p + r] = periodicPts update) ∧
      (∀ k ≥ p, ∀ q, update^[k] = update^[k + q] ↔ L ∣ q) ∧
      (∀ k ≥ p, IsLeast {q | 0 < q ∧ update^[k] = update^[k + q]} L) ∧
      (∀ x ∈ periodicPts update, minimalPeriod update x ∣ L ∧ minimalPeriod update x ≤ L) ∧
      (L = 1 ↔ update^[p] = update^[p + 1]) := by
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
    exists_stable_powers update

end Domains.Biology.Dynamics.BooleanStablePowers
