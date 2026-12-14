/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Center and commutator subgroup of a nonabelian group of order `p ^ 3`

For a nonabelian group `G` of order `p ^ 3`, the center has order `p`: it is nontrivial, it is not
all of `G`, and it cannot have index `p`, since a cyclic central quotient makes the group
commutative. The quotient `G ⧸ Z(G)` has order `p ^ 2` and is not cyclic, so it is commutative of
exponent `p`, a vector space of dimension `2` over `ZMod p`, hence isomorphic to `C_p × C_p`.
The commutator subgroup lies in the center, since the quotient is commutative, and is nontrivial,
so it is the center, which has prime order.

Source: Keith Conrad, *Groups of order p³*, expository notes, Lemma 3.2.
-/

namespace MetaMathlibExt

open Subgroup

@[expose] public section

/-- **Center and commutator subgroup of a nonabelian group of order $p^3$.** Let $C_p$ denote a
cyclic group of order $p$. Let $p$ be a prime and let $G$ be a nonabelian group of order $p^3$,
with center $Z = Z(G)$. Then:

1. $|Z| = p$;
2. the quotient group $G/Z$ is isomorphic to $C_p \times C_p$;
3. the commutator subgroup $[G, G]$ equals $Z$.

This includes $p = 2$. Here $C_p$ is `Multiplicative (ZMod p)`.

Source: Keith Conrad, *Groups of order $p^3$*, expository notes,
<https://kconrad.math.uconn.edu/blurbs/grouptheory/groupsp3.pdf>, Lemma 3.2, p. 4. -/
public theorem card_center_and_quotient_mulEquiv_and_commutator_eq_center {G : Type*} [Group G]
    (p : ℕ) [hp : Fact p.Prime] (hcard : Nat.card G = p ^ 3) (hnc : ∃ a b : G, a * b ≠ b * a) :
    Nat.card (center G) = p ∧
      Nonempty (G ⧸ center G ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) ∧
      commutator G = center G := by
  have hp' : p.Prime := hp.out
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 3 hp'.ne_zero)
  have hnotcomm : ∀ _ : IsMulCommutative G, False := fun h => by
    obtain ⟨a, b, hab⟩ := hnc
    exact hab (h.is_comm.comm a b)
  have hcenter_ne_top : center G ≠ ⊤ := fun h => by
    obtain ⟨a, b, hab⟩ := hnc
    have hb : b ∈ center G := h ▸ mem_top b
    exact hab (mem_center_iff.mp hb a)
  have hnotcyc : ¬ IsCyclic (G ⧸ center G) := fun hc =>
    hnotcomm (MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center (QuotientGroup.mk' (center G))
      (by rw [QuotientGroup.ker_mk']))
  have hmul : Nat.card (center G) * Nat.card (G ⧸ center G) = p ^ 3 := by
    rw [← index_eq_card, card_mul_index, hcard]
  obtain ⟨k, hk, hZ⟩ := (Nat.dvd_prime_pow hp').mp (Dvd.intro _ hmul)
  have hntG : Nontrivial G := by
    rw [← Finite.one_lt_card_iff_nontrivial, hcard]
    exact Nat.one_lt_pow (by norm_num) hp'.one_lt
  have hntZ : Nontrivial (center G) := (IsPGroup.of_card hcard).center_nontrivial
  have hk1 : k = 1 := by
    interval_cases k
    · exact absurd hZ (Finite.one_lt_card_iff_nontrivial.mpr hntZ).ne'
    · rfl
    · rw [hZ] at hmul
      have h2 : p ^ 2 * Nat.card (G ⧸ center G) = p ^ 2 * p := by rw [hmul]; ring
      have hQ : Nat.card (G ⧸ center G) = p := Nat.eq_of_mul_eq_mul_left (pow_pos hp'.pos 2) h2
      exact absurd (isCyclic_of_prime_card hQ) hnotcyc
    · exact absurd ((card_eq_iff_eq_top _).mp (by rw [hZ, hcard])) hcenter_ne_top
  subst hk1
  rw [pow_one] at hZ
  have hQ : Nat.card (G ⧸ center G) = p ^ 2 := by
    rw [hZ] at hmul
    have h1 : p * Nat.card (G ⧸ center G) = p * p ^ 2 := by rw [hmul]; ring
    exact Nat.eq_of_mul_eq_mul_left hp'.pos h1
  have hQcomm : IsMulCommutative (G ⧸ center G) := IsPGroup.isMulCommutative_of_card_eq_prime_sq hQ
  refine ⟨hZ, ?_, ?_⟩
  · have hpow : ∀ x : G ⧸ center G, x ^ p = 1 := by
      intro x
      obtain ⟨j, hj, hx⟩ := (Nat.dvd_prime_pow hp').mp (hQ ▸ orderOf_dvd_natCard x)
      rw [← orderOf_dvd_iff_pow_eq_one, hx]
      interval_cases j
      · exact one_dvd p
      · rw [pow_one]
      · exact absurd (isCyclic_of_orderOf_eq_card x (by rw [hx, hQ])) hnotcyc
    let _ : CommGroup (G ⧸ center G) :=
      { (inferInstance : Group (G ⧸ center G)) with mul_comm := hQcomm.is_comm.comm }
    let instM : Module (ZMod p) (Additive (G ⧸ center G)) :=
      AddCommGroup.zmodModule fun x => by
        change Additive.ofMul (Additive.toMul x ^ p) = Additive.ofMul 1
        rw [hpow]
    have : Fintype (Additive (G ⧸ center G)) := Fintype.ofFinite _
    have hMF : Module.Finite (ZMod p) (Additive (G ⧸ center G)) := Module.Finite.of_finite
    have hMFree : Module.Free (ZMod p) (Additive (G ⧸ center G)) := Module.Free.of_divisionRing _ _
    have hfr : Module.finrank (ZMod p) (Additive (G ⧸ center G)) = 2 := by
      have h := Module.card_eq_pow_finrank (K := ZMod p) (V := Additive (G ⧸ center G))
      rw [ZMod.card, Fintype.card_eq_nat_card] at h
      change Nat.card (G ⧸ center G) = _ at h
      rw [hQ] at h
      exact (Nat.pow_right_injective hp'.two_le h).symm
    have hfr2 : Module.finrank (ZMod p) (Additive (G ⧸ center G)) =
        Module.finrank (ZMod p) (ZMod p × ZMod p) := by
      rw [hfr, Module.finrank_prod, Module.finrank_self]
    let e : Additive (G ⧸ center G) ≃ₗ[ZMod p] ZMod p × ZMod p :=
      @LinearEquiv.ofFinrankEq (ZMod p) (Additive (G ⧸ center G)) (ZMod p × ZMod p) _ _ instM
        hMFree _ _ inferInstance inferInstance hMF inferInstance hfr2
    exact ⟨(AddEquiv.toMultiplicative e.toAddEquiv).trans (MulEquiv.prodMultiplicative _ _)⟩
  · have hle : commutator G ≤ center G :=
      (Subgroup.Normal.quotient_commutative_iff_commutator_le).mp hQcomm
    have hne : commutator G ≠ ⊥ := fun h =>
      hcenter_ne_top ((commutator_eq_bot_iff_center_eq_top G).mp h)
    have hdvd : Nat.card (commutator G) ∣ p := hZ ▸ card_dvd_of_le hle
    rcases (Nat.dvd_prime hp').mp hdvd with hc | hc
    · exact absurd ((card_eq_one).mp hc) hne
    · exact eq_of_le_of_card_ge hle (by rw [hZ, hc])

end

end MetaMathlibExt
