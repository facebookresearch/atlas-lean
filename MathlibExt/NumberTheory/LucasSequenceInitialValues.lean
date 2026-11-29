/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LucasSequence

/-!
# Initial values and recurrences of Lucas sequences

The defining equations for $U(p,q)$ and $V(p,q)$, where $p,q$ are integers and $q\ne0$, are
stated together with explicit coefficients, so that clients can evaluate terms without reducing
`lucasU`, `lucasV` or the parameter projections.

## References

* `MathlibExt.NumberTheory.LucasSequence` defines the sequences and proves `lucasU_add_two`.
-/

namespace MetaMathlibExt

/-- **Initial values and recurrences for the Lucas sequences.** For integers $p$ and $q$ with
$q\ne0$, the Lucas sequences $U(p,q)$ and $V(p,q)$ start at $(0,1)$ and $(2,p)$, respectively.
Both satisfy $X_{n+2}=pX_{n+1}-qX_n$ for every natural number $n$. -/
public theorem lucasU_lucasV_initial_and_recurrence (p q : ℤ) (hq : q ≠ 0) :
    let P : LucasSequenceParams := ⟨p, q, hq⟩
    (lucasU P 0 = 0 ∧ lucasU P 1 = 1 ∧
      ∀ n : ℕ, lucasU P (n + 2) = p * lucasU P (n + 1) - q * lucasU P n) ∧
    (lucasV P 0 = 2 ∧ lucasV P 1 = p ∧
      ∀ n : ℕ, lucasV P (n + 2) = p * lucasV P (n + 1) - q * lucasV P n) := by
  exact ⟨⟨rfl, rfl, lucasU_add_two ⟨p, q, hq⟩⟩, ⟨rfl, rfl, fun _ => rfl⟩⟩

end MetaMathlibExt
