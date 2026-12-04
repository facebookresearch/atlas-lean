/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.Sylow

/-!
# Groups of order `p * q`

The Sylow counts give a cyclicity criterion and two cyclic models for a group
whose order is the product of two distinct primes.
-/

set_option warningAsError true
set_option linter.style.longLine true

public section

/-- If `G` has order `p * q` for primes `p < q` with `p ∤ q - 1`, then `G` is cyclic
and is isomorphic both to the product of cyclic groups of orders `q` and `p` and to the cyclic
group of order `p * q`. The cyclic groups are the additive groups of `ZMod` written
multiplicatively.

J. S. Milne, [*Group Theory*](https://www.jmilne.org/math/CourseNotes/GT.pdf), version 4.01,
Example 5.14, p. 82, uses the conjugation action. Here the two Sylow counts instead show directly
that both Sylow subgroups are normal. -/
theorem isCyclic_of_prime_mul_prime_card {G : Type*} [Group G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hG : Nat.card G = p * q)
    (hndvd : ¬ p ∣ q - 1) :
    IsCyclic G ∧
      Nonempty (G ≃* Multiplicative (ZMod q) × Multiplicative (ZMod p)) ∧
      Nonempty (G ≃* Multiplicative (ZMod (p * q))) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by
    rw [hG]
    exact Nat.mul_ne_zero hp.ne_zero hq.ne_zero)
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  let P : Sylow p G := Classical.choice Sylow.nonempty
  let Q : Sylow q G := Classical.choice Sylow.nonempty
  have hcoprime : q.Coprime p := (Nat.coprime_primes hq hp).mpr (ne_of_gt hpq)
  have hpNotDvdQ : ¬ p ∣ q := hp.coprime_iff_not_dvd.mp hcoprime.symm
  have hqNotDvdP : ¬ q ∣ p := hq.coprime_iff_not_dvd.mp hcoprime
  have hPcard : Nat.card P = p := by
    rw [P.card_eq_multiplicity, hG, Nat.factorization_mul hp.ne_zero hq.ne_zero,
      Finsupp.add_apply, hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd hpNotDvdQ,
      add_zero, pow_one]
  have hQcard : Nat.card Q = q := by
    rw [Q.card_eq_multiplicity, hG, Nat.factorization_mul hp.ne_zero hq.ne_zero,
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hqNotDvdP, hq.factorization_self,
      zero_add, pow_one]
  have hPindex : (P : Subgroup G).index = q := by
    rw [Subgroup.index_eq_card_div, hG, hPcard, Nat.mul_div_cancel_left _ hp.pos]
  have hQindex : (Q : Subgroup G).index = p := by
    rw [Subgroup.index_eq_card_div, hG, hQcard, mul_comm p q, Nat.mul_div_cancel_left _ hq.pos]
  -- The number of Sylow `q`-subgroups cannot be `p`: both `p` and `1` are below `q`.
  have hQcount : Nat.card (Sylow q G) = 1 := by
    have hdiv : Nat.card (Sylow q G) ∣ p := by
      rw [← hQindex]
      exact Q.card_dvd_index
    rcases (Nat.dvd_prime hp).mp hdiv with h | h
    · exact h
    · have hmod := card_sylow_modEq_one q G
      rw [h] at hmod
      exact (hp.ne_one (hmod.eq_of_lt_of_lt hpq hq.one_lt)).elim
  -- The number of Sylow `p`-subgroups cannot be `q`: that would give `p ∣ q - 1`.
  have hPcount : Nat.card (Sylow p G) = 1 := by
    have hdiv : Nat.card (Sylow p G) ∣ q := by
      rw [← hPindex]
      exact P.card_dvd_index
    rcases (Nat.dvd_prime hq).mp hdiv with h | h
    · exact h
    · have hmod := card_sylow_modEq_one p G
      rw [h] at hmod
      exact (hndvd ((Nat.modEq_iff_dvd' hq.one_lt.le).mp hmod.symm)).elim
  let : Subsingleton (Sylow q G) := (Nat.card_eq_one_iff_unique.mp hQcount).1
  let : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp hPcount).1
  have : (Q : Subgroup G).Normal := Q.normal_of_subsingleton
  have : (P : Subgroup G).Normal := P.normal_of_subsingleton
  have hCardCoprime : (Nat.card Q).Coprime (Nat.card P) := by rwa [hQcard, hPcard]
  -- The complementary normal subgroups commute, so multiplication is a group isomorphism.
  have hcompl : Subgroup.IsComplement' (Q : Subgroup G) (P : Subgroup G) :=
    Subgroup.isComplement'_of_coprime (by rw [hQcard, hPcard, hG, mul_comm q p]) hCardCoprime
  have hcentral : (Q : Subgroup G) ≤ Subgroup.centralizer (P : Set G) :=
    Subgroup.commutator_eq_bot_iff_le_centralizer.mp
      (Subgroup.commutator_eq_bot_of_disjoint hcompl.disjoint)
  let f : Q × P →* G :=
    { toFun := fun x => (x.1 : G) * (x.2 : G)
      map_one' := one_mul 1
      map_mul' := fun x y => by
        have hcomm : (x.2 : G) * (y.1 : G) = (y.1 : G) * (x.2 : G) :=
          Subgroup.mem_centralizer_iff.mp (hcentral y.1.property) _ x.2.property
        change ((x.1 : G) * (y.1 : G)) * ((x.2 : G) * (y.2 : G)) =
          ((x.1 : G) * (x.2 : G)) * ((y.1 : G) * (y.2 : G))
        simp only [mul_assoc]
        rw [← mul_assoc (x.2 : G) (y.1 : G), hcomm, mul_assoc] }
  let e : Q × P ≃* G := MulEquiv.ofBijective f hcompl
  have hQcyc : IsCyclic Q := isCyclic_of_prime_card hQcard
  have hPcyc : IsCyclic P := isCyclic_of_prime_card hPcard
  have hGcyc : IsCyclic G :=
    e.isCyclic.mp (Group.isCyclic_prod_iff.mpr ⟨hQcyc, hPcyc, hCardCoprime⟩)
  let eQ : Q ≃* Multiplicative (ZMod q) := by
    exact (congrArg (fun n => Q ≃* Multiplicative (ZMod n)) hQcard).mp
      (zmodCyclicMulEquiv hQcyc).symm
  let eP : P ≃* Multiplicative (ZMod p) := by
    exact (congrArg (fun n => P ≃* Multiplicative (ZMod n)) hPcard).mp
      (zmodCyclicMulEquiv hPcyc).symm
  refine ⟨hGcyc, ⟨e.symm.trans (eQ.prodCongr eP)⟩, ?_⟩
  rw [← hG]
  exact ⟨(zmodCyclicMulEquiv hGcyc).symm⟩
