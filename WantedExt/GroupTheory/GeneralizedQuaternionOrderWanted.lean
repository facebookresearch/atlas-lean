/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The generalized quaternion presentation defines a group of order 2^n

For `n ≥ 3`, the group `Qₙ = ⟨a, b | a ^ (2 ^ (n - 1)) = 1,
a ^ (2 ^ (n - 2)) = b ^ 2, b * a * b⁻¹ = a⁻¹⟩` (the generalized quaternion
group) has order `2 ^ n`.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace MathlibExt.GroupTheory.GeneralizedQuaternionOrderWanted

abbrev generalizedQuaternionGroup (n : ℕ) : Type :=
  PresentedGroup ({FreeGroup.of 0 ^ (2 ^ (n - 1)),
    FreeGroup.of 0 ^ (2 ^ (n - 2)) * (FreeGroup.of 1 ^ 2)⁻¹,
    FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0} :
      Set (FreeGroup (Fin 2)))

/-- **The generalized quaternion presentation defines a group of order `2 ^ n`.**
For `n ≥ 3`, the group `Qₙ = ⟨a, b | a ^ (2 ^ (n - 1)) = 1,
a ^ (2 ^ (n - 2)) = b ^ 2, b * a * b⁻¹ = a⁻¹⟩` with generators `a = of 0`,
`b = of 1` and relators `a ^ (2 ^ (n - 1))`,
`a ^ (2 ^ (n - 2)) * (b ^ 2)⁻¹` and `b * a * b⁻¹ * a` has order `2 ^ n`.

Sources: J. S. Milne, *Group Theory*, version 4.01 (November 6, 2025),
<https://www.jmilne.org/math/CourseNotes/GT.pdf>, Chapter 2, Example 2.7(b) and footnote 3
(p. 35); K. Conrad, *Generalized quaternions*,
<https://kconrad.math.uconn.edu/blurbs/grouptheory/genquat.pdf>, Definition 3.1, Theorem 3.2
and Theorem 3.3. -/
public theorem_wanted generalizedQuaternionOrder (n : ℕ) (hn : 3 ≤ n) :
    Nat.card (generalizedQuaternionGroup n) = 2 ^ n

end MathlibExt.GroupTheory.GeneralizedQuaternionOrderWanted
