/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

@[expose] public section

/-!
# Groups of order $p^2$

A group whose order is the square of a prime $p$ is isomorphic to the direct product
$C_p \times C_p$ or to $C_{p^2}$, where $C_n$ denotes a cyclic group of order $n$.

## References

* J. S. Milne, *Group Theory*, version 4.01 (2025), Proposition 4.18, p. 63, and p. 13 for the
  notation $C_n$, <https://www.jmilne.org/math/CourseNotes/GT.pdf>.
* K. Conrad, *Conjugation in a group*, Corollary 6.11, p. 14,
  <https://kconrad.math.uconn.edu/blurbs/grouptheory/conjclass.pdf>.
-/

namespace WantedExt.GroupTheory.GroupsOfOrderPrimeSqWanted

/-- **Groups of order $p^2$ are $C_p \times C_p$ or $C_{p^2}$.** Let $C_n$ denote a cyclic group
of order $n$. Let $p$ be a prime and $G$ a group of order $p^2$. Then $G$ is isomorphic to the
direct product $C_p \times C_p$ or to $C_{p^2}$.

Source: J. S. Milne, *Group Theory*, Proposition 4.18; K. Conrad, *Conjugation in a group*,
Corollary 6.11. -/
public theorem_wanted groups_of_order_prime_sq {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    (hG : Nat.card G = p ^ 2) :
    Nonempty (G ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) ∨
      Nonempty (G ≃* Multiplicative (ZMod (p ^ 2)))

end WantedExt.GroupTheory.GroupsOfOrderPrimeSqWanted
