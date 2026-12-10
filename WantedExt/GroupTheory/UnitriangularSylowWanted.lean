/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.UnitriangularSylow

public section

namespace MathlibExt.GroupTheory.UnitriangularSylowWanted

open Matrix.GeneralLinearGroup

/-- For prime `p` and `1 ≤ n`, the order of `GL (Fin n) (ZMod p)` is
`∏ i : Fin n, (p ^ n - p ^ i.val)`, with `p`-adic valuation `n * (n - 1) / 2`
(so its `p`-part is `p ^ (n * (n - 1) / 2)`).
The subgroup of upper triangular matrices with every diagonal entry equal to `1`
has order `p ^ (n * (n - 1) / 2)` and is a Sylow `p`-subgroup.

This matches the proved `Matrix.GeneralLinearGroup.upperUnitriangular_sylow`;
its valuation clause gives the page's `p`-part formula by `congrArg (p ^ ·)`.

Source: J. S. Milne, *Group Theory*, version 4.01 (2025), Example 5.3, pp. 78–79,
https://www.jmilne.org/math/CourseNotes/GT.pdf. -/
theorem_wanted upperUnitriangular_sylow (p n : ℕ) [Fact p.Prime] (hn : 1 ≤ n) :
    Nat.card (GL (Fin n) (ZMod p)) = (∏ i : Fin n, (p ^ n - p ^ i.val)) ∧
      (Nat.card (GL (Fin n) (ZMod p))).factorization p = n * (n - 1) / 2 ∧
      Nat.card (upperUnitriangular p n) = p ^ (n * (n - 1) / 2) ∧
      ∃ P : Sylow p (GL (Fin n) (ZMod p)),
        (P : Subgroup (GL (Fin n) (ZMod p))) = upperUnitriangular p n

end MathlibExt.GroupTheory.UnitriangularSylowWanted
