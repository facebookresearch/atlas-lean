/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import MathlibExt.GroupTheory.SpecificGroups.Dihedral.IndexTwo

/-!
# Groups of order `2 * p`

For an odd prime `p`, a group of order `2 * p` is cyclic or dihedral, and not both. Cauchy's
theorem gives a cyclic subgroup `H` of order `p`, hence of index two. An element `g` outside `H`
has `g ^ 2 ∈ H`; since `p` is odd, order `p` would put `g` in `H`, and order `2 * p` would make the
group cyclic. So in a noncyclic group every element outside `H` squares to `1`, and the group is
dihedral.

## References

* J. S. Milne, [*Group Theory*](https://www.jmilne.org/math/CourseNotes/GT.pdf),
  version 4.01, Corollary 4.15, p. 62, and Example 1.36(b), p. 19.
-/

set_option autoImplicit false

namespace MetaMathlibExt

public section

/-- **A group of order $2p$ is cyclic or dihedral.** Let $p$ be an odd prime and $G$ a group of
order $2p$. Then $G$ is cyclic, or $G$ is isomorphic to the dihedral group $D_p$ of order $2p$.
These two cases exclude each other, since $D_p$ is not abelian for $p \ge 3$.

Source: J. S. Milne, *Group Theory*, version 4.01 (2025), Corollary 4.15, p. 62, for the
dichotomy, and Example 1.36(b), p. 19, for $D_p$ being nonabelian,
<https://www.jmilne.org/math/CourseNotes/GT.pdf>. That the two cases exclude each other is derived
here. -/
theorem isCyclic_xor_nonempty_mulEquiv_dihedralGroup_of_card_eq_two_mul_prime
    {G : Type*} [Group G] {p : ℕ} (hp : p.Prime) (hodd : Odd p) (hG : Nat.card G = 2 * p) :
    (IsCyclic G ∧ ¬Nonempty (G ≃* DihedralGroup p)) ∨
      (¬IsCyclic G ∧ Nonempty (G ≃* DihedralGroup p)) := by
  have : Finite G :=
    Nat.finite_of_card_ne_zero (by rw [hG]; exact Nat.mul_ne_zero two_ne_zero hp.ne_zero)
  have hnotboth : ¬(IsCyclic G ∧ Nonempty (G ≃* DihedralGroup p)) := by
    rintro ⟨hc, ⟨e⟩⟩
    exact DihedralGroup.not_isCyclic hp.one_lt.ne' (e.isCyclic.mp hc)
  by_cases hc : IsCyclic G
  · exact Or.inl ⟨hc, fun h => hnotboth ⟨hc, h⟩⟩
  refine Or.inr ⟨hc, ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) p (hG ▸ dvd_mul_left p 2)
  set H := Subgroup.zpowers x
  have hH : Nat.card H = p := by rw [Nat.card_zpowers, hx]
  have hindex : H.index = 2 := by
    have h := H.card_mul_index
    rw [hH, hG, mul_comm 2 p] at h
    exact Nat.eq_of_mul_eq_mul_left hp.pos h
  have houtside : ∀ g : G, g ∉ H → g ^ 2 = 1 := by
    intro g hg
    have hsq : g ^ 2 ∈ H := Subgroup.sq_mem_of_index_two hindex g
    have hdvd : orderOf g ∣ 2 * p := hG ▸ orderOf_dvd_natCard g
    obtain ⟨a, b, ha, hb, hab⟩ := Nat.dvd_mul.mp hdvd
    rcases (Nat.dvd_prime Nat.prime_two).mp ha with ha1 | ha2 <;>
      rcases (Nat.dvd_prime hp).mp hb with hb1 | hbp
    · rw [ha1, hb1] at hab
      exact absurd ((orderOf_eq_one_iff.mp hab.symm) ▸ H.one_mem) hg
    · exfalso
      apply hg
      rw [ha1, hbp, one_mul] at hab
      obtain ⟨k, hk⟩ := hodd
      have hgp : g ^ p = 1 := by rw [hab]; exact pow_orderOf_eq_one g
      have hgk : g = (g ^ 2) ^ (k + 1) := by
        rw [← pow_mul]
        calc g = g ^ p * g := by rw [hgp, one_mul]
          _ = g ^ (2 * (k + 1)) := by rw [← pow_succ, hk]; ring_nf
      rw [hgk]
      exact H.pow_mem hsq _
    · rw [ha2, hb1, mul_one] at hab
      rw [hab]
      exact pow_orderOf_eq_one g
    · rw [ha2, hbp] at hab
      exact absurd (isCyclic_of_orderOf_eq_card g (by rw [← hab, hG])) hc
  obtain ⟨e⟩ := nonempty_mulEquiv_dihedralGroup_of_index_eq_two H inferInstance hindex houtside
  exact ⟨hH ▸ e⟩

end

end MetaMathlibExt
