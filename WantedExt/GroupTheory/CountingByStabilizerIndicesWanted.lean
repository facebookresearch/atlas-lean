/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.Index

@[expose] public section

namespace MathlibExt.GroupTheory.CountingByStabilizerIndicesWanted

/-- **Counting a finite set by the indices of its point stabilizers.** Let a group `G` act on a
finite set `X`, and choose points `x i`, indexed by `Fin m`, whose orbit classes give a bijection
with all orbits. Then `|X| = ∑ i, [G : G_{x i}]`.

Source: J. S. Milne, *Group Theory*, v4.01 (2025), Chapter 4, Corollary 4.8, p. 61, and
Proposition 4.11, equation (20), p. 62, https://www.jmilne.org/math/CourseNotes/GT.pdf. -/
public theorem_wanted card_eq_sum_index_stabilizer (G X : Type*) [Group G] [MulAction G X]
    [Fintype X] (m : ℕ) (x : Fin m → X)
    (hx : Function.Bijective
      (fun i : Fin m => (Quotient.mk'' (x i) : MulAction.orbitRel.Quotient G X))) :
    Fintype.card X = ∑ i : Fin m, (MulAction.stabilizer G (x i)).index

end MathlibExt.GroupTheory.CountingByStabilizerIndicesWanted
