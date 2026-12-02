/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.Jacobson.NonJacobson

/-!
# Tests for the isolated non-closed point of a non-Jacobson ring
-/

@[expose] public section

namespace MathlibExtTest.RingTheory.Jacobson.NonJacobson

/-- If every prime `p` with an element `f ∉ p` such that `V(p) ∩ D(f) = {p}` is maximal, the ring is
Jacobson. -/
example {R : Type*} [CommRing R]
    (h : ∀ p : Ideal R, p.IsPrime → ∀ f ∉ p,
      (∀ q : Ideal R, q.IsPrime → p ≤ q → f ∉ q → q = p) → p.IsMaximal) :
    IsJacobsonRing R := by
  by_contra hR
  obtain ⟨p, hp, hpm, f, hf, hiso, -⟩ :=
    exists_isPrime_not_isMaximal_isField_of_not_isJacobsonRing hR
  exact hpm (h p hp f hf hiso)

end MathlibExtTest.RingTheory.Jacobson.NonJacobson
