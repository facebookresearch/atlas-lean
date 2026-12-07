/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RotationMap
public import Mathlib.Data.Fintype.Sum

import Mathlib.Tactic.FieldSimp

/-!
# Balanced replacement product of rotation maps

A rotation map `G` on `V` with labels `K` and a rotation map `H` on `K` with labels `L` give
an involution on `(V × K) × (L ⊕ L)`. The first copy of `L` takes an `H`-step in the cloud at
`v`; the second repeats the `G`-step `|L|` times when `L` is finite. No finiteness or nonemptiness
is needed for the involution. For finite `V`, `K` and nonempty finite `L`, the normalized walk
operator is the average of the cloud walk and pullback along `G.rot`.

## References

* Omer Reingold, Salil Vadhan, and Avi Wigderson, *Entropy Waves, the Zig-Zag Graph Product, and
  New Constant-Degree Expanders*, Annals of Mathematics 155 (2002), 157–187, Definition 6.6 and
  the normalized adjacency identity at the start of the proof of Theorem 6.7 (p. 184).
-/

@[expose] public section

open Matrix

namespace MathlibExt.Combinatorics.RotationMap

variable {V K L : Type*}

/-- **Balanced replacement product of rotation maps.** Given `G` on `V` with labels `K` and
`H` on `K` with labels `L`, the product has vertices `V × K` and labels `L ⊕ L`. If
`H.rot (k, i) = (k', j)`, then the label `inl i` sends `(v, k)` to `(v, k')` with return label
`inl j`. The label `inr i` sends `(v, k)` to `G.rot (v, k)` with the same return label `inr i`.
For finite `L` this gives degree `2 |L|`, with one copy of the `G`-edge for each `i : L`.
The empty label type gives an edgeless product. This is Reingold, Vadhan and Wigderson,
Definition 6.6 (p. 184), with the two label blocks represented by a sum type. -/
def balancedReplacement (G : RotationMap V K) (H : RotationMap K L) :
    RotationMap (V × K) (L ⊕ L) where
  rot
    | ((v, k), .inl i) =>
      let q := H.rot (k, i)
      ((v, q.1), .inl q.2)
    | (p, .inr i) => (G.rot p, .inr i)
  rot_rot := by
    rintro ⟨⟨v, k⟩, i | i⟩
    · simp [H.rot_rot]
    · simp [G.rot_rot]

/-- **The balanced replacement walk averages the two lifted walks.** For finite vertex and
label types and nonempty `L`, the normalized adjacency action at `(v, k)` on a real function
`f` is half the sum of the normalized `H`-walk on `k' ↦ f (v, k')` at `k` and
`f (G.rot (v, k))`. Each normalization divides by the corresponding degree. This is
`M = (Ã + B̃) / 2` in the proof of Reingold, Vadhan and Wigderson, Theorem 6.7 (p. 184). -/
theorem balancedReplacement_normalized_mulVec_apply
    [Fintype V] [Fintype K] [Fintype L] [DecidableEq V] [DecidableEq K] [Nonempty L]
    (G : RotationMap V K) (H : RotationMap K L) (f : V × K → ℝ) (v : V) (k : K) :
    (((G.balancedReplacement H).adjMatrix *ᵥ f) (v, k)) / (Fintype.card (L ⊕ L) : ℝ) =
      (((H.adjMatrix *ᵥ fun k' => f (v, k')) k) / (Fintype.card L : ℝ) + f (G.rot (v, k))) / 2 := by
  rw [adjMatrix_mulVec_apply, Fintype.sum_sum_type, adjMatrix_mulVec_apply]
  simp only [balancedReplacement, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_sum, Nat.cast_add]
  rw [← two_mul (Fintype.card L : ℝ)]
  have hd : (Fintype.card L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  field_simp [hd]

end MathlibExt.Combinatorics.RotationMap
