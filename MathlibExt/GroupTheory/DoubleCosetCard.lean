/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.GroupTheory.Index

/-! # Counting the elements of a double coset -/

@[expose] public section

open scoped Pointwise

namespace DoubleCoset

/-- For subgroups `H, K` of a group `G` and `w ∈ G`, inversion takes `H w K` to `K w⁻¹ H`.

Sources: Matsen, Billey, Kas and Konvalinka, *Tanglegrams: a reduction tool for mathematical
phylogenetics*, arXiv:1507.04784, §2.3, Definition 13 and Proposition 14. -/
theorem inv_doubleCoset {G : Type*} [Group G] (H K : Subgroup G) (w : G) :
    (doubleCoset w H K)⁻¹ = doubleCoset w⁻¹ K H := by
  simp only [doubleCoset, mul_inv_rev, Set.inv_singleton, inv_coe_set, mul_assoc]

/-- For subgroups `H, K` of a group `G` and `w ∈ G`, the size of `H w K` is the order of `K`
times the index of `H ∩ w K w⁻¹` in `H`. Cardinalities and indices are natural numbers, zero
when infinite. No normality is assumed.

Sources: Matsen, Billey, Kas and Konvalinka, *Tanglegrams: a reduction tool for mathematical
phylogenetics*, arXiv:1507.04784, §2.3, coset facts preceding Proposition 15; the natural-number
form for arbitrary groups is derived here. -/
theorem ncard_eq_card_mul_relIndex {G : Type*} [Group G] (H K : Subgroup G) (w : G) :
    (doubleCoset w H K).ncard = Nat.card K * (K.map (MulAut.conj w).toMonoidHom).relIndex H := by
  let q : G ⧸ K := w
  have horbit : ((↑) : G → G ⧸ K) '' ((H : Set G) * {w}) = MulAction.orbit H q := by
    ext x
    rw [Set.mul_singleton, Set.image_image, MulAction.mem_orbit_iff]
    exact ⟨fun ⟨h, hh, he⟩ => ⟨⟨h, hh⟩, he⟩, fun ⟨h, he⟩ => ⟨h, h.property, he⟩⟩
  have hstab : MulAction.stabilizer G q = K.map (MulAut.conj w).toMonoidHom := by
    have hq : q = w • ((1 : G) : G ⧸ K) := by
      change (w : G ⧸ K) = ((w * 1 : G) : G ⧸ K)
      rw [mul_one]
    rw [hq, MulAction.stabilizer_smul_eq_stabilizer_map_conj, MulAction.stabilizer_quotient]
  change Nat.card (((H : Set G) * {w}) * (K : Set G)) = _
  rw [K.card_mul_eq_card_subgroup_mul_card_quotient, horbit, Nat.card_coe_set_eq,
    ← MulAction.index_stabilizer, ← MulAction.stabilizer_subgroupOf, hstab, Subgroup.relIndex]

end DoubleCoset
