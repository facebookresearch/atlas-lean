/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.NormNum.Prime

/-!
# A group of order 99 is the direct product of its Sylow subgroups

Let `G` be a group of order `99 = 3² · 11`. Its Sylow `3`-subgroup `P` (of order `9`) and its
Sylow `11`-subgroup `Q` (of order `11`) are normal, `P ∩ Q = 1` and `P` and `Q` generate `G`, so
`G` is their internal direct product; and `G` is abelian.

The number of Sylow `11`-subgroups divides `9` and is `1` modulo `11`, so it is `1`; the number of
Sylow `3`-subgroups divides `11` and is `1` modulo `3`, so it is `1`. Unique Sylow subgroups are
normal. The orders `9` and `11` are coprime, so `P ⊓ Q = ⊥`, and `|P ⊔ Q|` is divisible by `99`,
so `P ⊔ Q = ⊤`. A group of order `p²` is abelian and a group of prime order is cyclic, and
elements of normal subgroups with trivial intersection commute, so `P` and `Q` lie in the center.

## Main results

* `Sylow.normal_and_isCompl_and_commutative_of_card_eq_99`

## References

* J. S. Milne, *Group Theory*, version 4.01 (2025), Chapter 5, Example 5.13, p. 82, first
  argument; Chapter 4, Remark 4.22(b), p. 64, for the direct product,
  https://www.jmilne.org/math/CourseNotes/GT.pdf.
-/

@[expose] public section

namespace Sylow

/-- **A group of order 99 is the direct product of its Sylow subgroups.** Let `G` be a group of
order `99`, `P` a Sylow `3`-subgroup and `Q` a Sylow `11`-subgroup. Then `P` has order `9` and `Q`
has order `11`, both are normal, `P ⊓ Q = ⊥` and `P ⊔ Q = ⊤`, so that `G` is their internal
direct product; and `G` is abelian.

Source: J. S. Milne, *Group Theory*, version 4.01 (2025), Chapter 5, Example 5.13, p. 82, first
argument; Chapter 4, Remark 4.22(b), p. 64, for the direct product,
https://www.jmilne.org/math/CourseNotes/GT.pdf. -/
theorem normal_and_isCompl_and_commutative_of_card_eq_99 {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 99) (P : Sylow 3 G) (Q : Sylow 11 G) :
    Nat.card P = 9 ∧ Nat.card Q = 11 ∧ (P : Subgroup G).Normal ∧ (Q : Subgroup G).Normal ∧
      (P : Subgroup G) ⊓ Q = ⊥ ∧ (P : Subgroup G) ⊔ Q = ⊤ ∧ ∀ a b : G, a * b = b * a := by
  have h3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h11 : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have h99 : (99 : ℕ) = 3 ^ 2 * 11 := by norm_num
  have hP : Nat.card P = 9 := by
    rw [P.card_eq_multiplicity, hG, h99, Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.Prime.factorization_pow Nat.prime_three]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ 3 ∣ 11 by norm_num)]
  have hQ : Nat.card Q = 11 := by
    rw [Q.card_eq_multiplicity, hG, h99, Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.Prime.factorization_pow Nat.prime_three]
    simp [Nat.Prime.factorization_self (show Nat.Prime 11 by norm_num)]
  have hPi : (P : Subgroup G).index = 11 := by
    have := (P : Subgroup G).card_mul_index
    rw [hP, hG] at this
    omega
  have hQi : (Q : Subgroup G).index = 9 := by
    have := (Q : Subgroup G).card_mul_index
    rw [hQ, hG] at this
    omega
  have hn11 : Nat.card (Sylow 11 G) = 1 := by
    have hmod := card_sylow_modEq_one (p := 11) (G := G)
    have hdvd := Q.card_dvd_index
    rw [hQi] at hdvd
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    unfold Nat.ModEq at hmod
    interval_cases h : Nat.card (Sylow 11 G) <;> simp_all
  have hn3 : Nat.card (Sylow 3 G) = 1 := by
    have hmod := card_sylow_modEq_one (p := 3) (G := G)
    have hdvd := P.card_dvd_index
    rw [hPi] at hdvd
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    unfold Nat.ModEq at hmod
    interval_cases h : Nat.card (Sylow 3 G) <;> simp_all
  have hPn : (P : Subgroup G).Normal := by
    have : Subsingleton (Sylow 3 G) := (Nat.card_eq_one_iff_unique.mp hn3).1
    exact P.normal_of_subsingleton
  have hQn : (Q : Subgroup G).Normal := by
    have : Subsingleton (Sylow 11 G) := (Nat.card_eq_one_iff_unique.mp hn11).1
    exact Q.normal_of_subsingleton
  have hinf : (P : Subgroup G) ⊓ Q = ⊥ :=
    disjoint_iff.mp (Subgroup.disjoint_of_coprime_natCard (by rw [hP, hQ]; norm_num))
  have hsup : (P : Subgroup G) ⊔ Q = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    have h9 : 9 ∣ Nat.card ((P : Subgroup G) ⊔ Q : Subgroup G) := by
      have := Subgroup.card_dvd_of_le (le_sup_left : (P : Subgroup G) ≤ (P : Subgroup G) ⊔ Q)
      rwa [hP] at this
    have h11' : 11 ∣ Nat.card ((P : Subgroup G) ⊔ Q : Subgroup G) := by
      have := Subgroup.card_dvd_of_le (le_sup_right : (Q : Subgroup G) ≤ (P : Subgroup G) ⊔ Q)
      rwa [hQ] at this
    have h99' : 99 ∣ Nat.card ((P : Subgroup G) ⊔ Q : Subgroup G) :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h9 h11'
    have hle : Nat.card ((P : Subgroup G) ⊔ Q : Subgroup G) ≤ 99 :=
      hG ▸ Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card _)
    rw [hG]
    exact le_antisymm hle (Nat.le_of_dvd Nat.card_pos h99')
  have hPcomm : IsMulCommutative (P : Subgroup G) :=
    IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) (by rw [hP]; norm_num)
  have hQcyc : IsCyclic (Q : Subgroup G) := isCyclic_of_prime_card (p := 11) hQ
  have hdisj : Disjoint (P : Subgroup G) Q := disjoint_iff.mpr hinf
  have hPQ : (Q : Subgroup G) ≤ Subgroup.centralizer (P : Set G) := fun y hy =>
    Subgroup.mem_centralizer_iff.mpr fun x hx =>
      Subgroup.commute_of_normal_of_disjoint _ _ hPn hQn hdisj x y hx hy
  have hQP : (P : Subgroup G) ≤ Subgroup.centralizer (Q : Set G) :=
    Subgroup.le_centralizer_iff.mp hPQ
  have hPc : (P : Subgroup G) ≤ Subgroup.center G := by
    have htop : ⊤ ≤ Subgroup.centralizer (P : Set G) := hsup ▸
      sup_le ((Subgroup.le_centralizer_iff_isMulCommutative).mpr hPcomm) hPQ
    exact fun x hx => Subgroup.mem_center_iff.mpr fun g =>
      (Subgroup.mem_centralizer_iff.mp (htop (Subgroup.mem_top g)) x hx).symm
  have hQc : (Q : Subgroup G) ≤ Subgroup.center G := by
    have htop : ⊤ ≤ Subgroup.centralizer (Q : Set G) := hsup ▸
      sup_le hQP ((Subgroup.le_centralizer_iff_isMulCommutative).mpr inferInstance)
    exact fun x hx => Subgroup.mem_center_iff.mpr fun g =>
      (Subgroup.mem_centralizer_iff.mp (htop (Subgroup.mem_top g)) x hx).symm
  have hcenter : Subgroup.center G = ⊤ := top_le_iff.mp (hsup ▸ sup_le hPc hQc)
  refine ⟨hP, hQ, hPn, hQn, hinf, hsup, fun a b => ?_⟩
  exact (Subgroup.mem_center_iff.mp (hcenter ▸ Subgroup.mem_top b) a)

end Sylow
