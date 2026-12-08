/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverage
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Periods of Lucas sequences modulo a least common multiple

This module proves `MetaMathlibExt.lucasUPeriod_lcm`: for a Lucas sequence with integer
parameters $P$ and $Q \ne 0$, and positive integers $m$ and $n$ with $mn$ coprime to $Q$,
the period and the restricted period modulo $\operatorname{lcm}(m, n)$ are the least common
multiples of the periods modulo $m$ and $n$, and the same holds for every positive iterate
of both period maps, each taken to be zero when it has no positive return of the required kind.
The full period divides an index exactly for common returns modulo
each factor. The restricted period is the least positive index with a term divisible by the
modulus and a successor coprime to it, or 0 when there is none; Cassini's identity makes
the restricted period zero at every modulus not coprime to $Q$, while
`lucasUPeriod_isPeriod_of_secondOrder` makes it positive at positive moduli coprime to $Q$,
and a division-algorithm argument shows the least such index divides every other. All
auxiliary lemmas are private.

## References

* Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
  Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 1.2.
-/

namespace MetaMathlibExt

@[expose] public section

private theorem int_dvd_lcm_iff (a b : ℕ) (z : ℤ) :
    ((Nat.lcm a b : ℕ) : ℤ) ∣ z ↔ (a : ℤ) ∣ z ∧ (b : ℤ) ∣ z := by
  have e : ∀ c : ℕ, ((c : ℤ) ∣ z ↔ c ∣ z.natAbs) := fun c => by
    rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast]
  rw [e, e, e, Nat.lcm_dvd_iff]

private theorem lucasUPeriod_lcm_uncond (params : LucasSequenceParams) (a b : ℕ) :
    lucasUPeriod params (Nat.lcm a b) =
      Nat.lcm (lucasUPeriod params a) (lucasUPeriod params b) := by
  have key : ∀ r, lucasUPeriod params (Nat.lcm a b) ∣ r ↔
      Nat.lcm (lucasUPeriod params a) (lucasUPeriod params b) ∣ r := by
    intro r
    rw [lucasUPeriod_dvd_iff, int_dvd_lcm_iff, int_dvd_lcm_iff, and_and_and_comm,
      ← lucasUPeriod_dvd_iff params a r, ← lucasUPeriod_dvd_iff params b r,
      Nat.lcm_dvd_iff]
  exact Nat.dvd_antisymm ((key _).mpr dvd_rfl) ((key _).mp dvd_rfl)

private theorem isCoprime_of_modEq (a b : ℤ) (m : ℕ) (h : a ≡ b [ZMOD (m : ℤ)])
    (ha : IsCoprime a (m : ℤ)) : IsCoprime b (m : ℤ) := by
  rw [Int.modEq_iff_dvd] at h
  obtain ⟨x, y, hxy⟩ := ha
  obtain ⟨k, hk⟩ := h
  exact ⟨x, y - x * k, by linear_combination hxy + x * hk⟩

private theorem isCoprime_of_isUnit (x : ℤ) (y : ℤ) (hx : IsUnit x) :
    IsCoprime x y := by
  obtain ⟨u, rfl⟩ := hx
  exact ⟨↑u⁻¹, 0, by simp⟩

private theorem lucasU_shift_modEq (params : LucasSequenceParams) (m t q : ℕ)
    (hm : 0 < m) (hcop : IsCoprime (m : ℤ) params.q) :
    lucasU params (t + q * lucasURestrictedPeriod params m) ≡
      (lucasU params (lucasURestrictedPeriod params m + 1)) ^ q * lucasU params t
      [ZMOD (m : ℤ)] := by
  have hw : ∀ k, lucasU params (t + (k + 2)) =
      params.p * lucasU params (t + (k + 1)) - params.q * lucasU params (t + k) := by
    intro k
    have h := lucasU_add_two params (t + k)
    rw [show t + (k + 2) = t + k + 2 by omega, show t + (k + 1) = t + k + 1 by omega]
    exact h
  have hρ := (lucasUPeriod_isPeriod_of_secondOrder params m hm hcop
    (fun k => lucasU params (t + k)) hw).2.2.2
  induction q with
  | zero =>
    simp
  | succ q ih =>
    have h1 := hρ (q * lucasURestrictedPeriod params m)
    have h3 : lucasU params (lucasURestrictedPeriod params m + 1) *
        (lucasU params (lucasURestrictedPeriod params m + 1) ^ q * lucasU params t) =
        lucasU params (lucasURestrictedPeriod params m + 1) ^ (q + 1) *
          lucasU params t := by
      rw [pow_succ']; ring
    rw [show t + (q + 1) * lucasURestrictedPeriod params m =
      t + (q * lucasURestrictedPeriod params m + lucasURestrictedPeriod params m) by ring]
    rw [← h3]
    exact h1.trans (ih.mul_left _)

private theorem restricted_nonempty_of_pos (params : LucasSequenceParams) (k : ℕ)
    (h : 0 < lucasURestrictedPeriod params k) :
    {s : ℕ | 0 < s ∧ (k : ℤ) ∣ lucasU params s ∧
      IsCoprime (lucasU params (s + 1)) (k : ℤ)}.Nonempty := by
  by_contra hne
  have hempty : {s : ℕ | 0 < s ∧ (k : ℤ) ∣ lucasU params s ∧
      IsCoprime (lucasU params (s + 1)) (k : ℤ)} = ∅ :=
    Set.not_nonempty_iff_eq_empty.mp hne
  simp only [lucasURestrictedPeriod, hempty, Nat.sInf_empty, lt_self_iff_false] at h

private theorem isCoprime_q_of_return (params : LucasSequenceParams) (k s : ℕ)
    (hs : s ≠ 0) (hzero : (k : ℤ) ∣ lucasU params s)
    (hm : IsCoprime (lucasU params (s + 1)) (k : ℤ)) :
    IsCoprime (k : ℤ) params.q := by
  have hC := lucasU_cassini params s
  have h1 : (k : ℤ) ∣ lucasU params s * lucasU params (s + 2) :=
    dvd_mul_of_dvd_left hzero _
  have h2 : params.q ^ s - lucasU params (s + 1) ^ 2 =
      -(lucasU params s * lucasU params (s + 2)) := by
    linear_combination -hC
  have h3 : (k : ℤ) ∣ params.q ^ s - lucasU params (s + 1) ^ 2 := by
    rw [h2]
    exact dvd_neg.mpr h1
  have h4 : lucasU params (s + 1) ^ 2 ≡ params.q ^ s [ZMOD (k : ℤ)] :=
    Int.modEq_iff_dvd.mpr h3
  have h5 : IsCoprime (lucasU params (s + 1) ^ 2) (k : ℤ) := hm.pow_left
  have h6 : IsCoprime (params.q ^ s) (k : ℤ) := isCoprime_of_modEq _ _ _ h4 h5
  exact h6.symm.of_isCoprime_of_dvd_right (dvd_pow_self params.q hs)

private theorem lucasURestrictedPeriod_eq_zero_of_not_coprime
    (params : LucasSequenceParams) (k : ℕ)
    (hcop : ¬ IsCoprime (k : ℤ) params.q) :
    lucasURestrictedPeriod params k = 0 := by
  by_contra hne
  have hpos : 0 < lucasURestrictedPeriod params k := Nat.pos_of_ne_zero hne
  obtain ⟨-, hρdvd, hρcop⟩ :=
    Nat.sInf_mem (restricted_nonempty_of_pos params k hpos)
  exact hcop (isCoprime_q_of_return params k (lucasURestrictedPeriod params k)
    (ne_of_gt hpos) hρdvd hρcop)

private theorem restricted_mem_of_dvd (params : LucasSequenceParams) (m s : ℕ)
    (hm : 0 < m) (hcop : IsCoprime (m : ℤ) params.q)
    (hdvd : lucasURestrictedPeriod params m ∣ s) :
    (m : ℤ) ∣ lucasU params s ∧ IsCoprime (lucasU params (s + 1)) (m : ℤ) := by
  obtain ⟨-, hρpos, -, -⟩ :=
    lucasUPeriod_isPeriod_of_secondOrder params m hm hcop _ (lucasU_add_two params)
  obtain ⟨q, hq⟩ := hdvd
  have hM : IsCoprime (lucasU params (lucasURestrictedPeriod params m + 1)) (m : ℤ) := by
    obtain ⟨-, -, hM⟩ := Nat.sInf_mem (restricted_nonempty_of_pos params m hρpos)
    exact hM
  have hMq : IsCoprime ((lucasU params (lucasURestrictedPeriod params m + 1)) ^ q)
      (m : ℤ) := hM.pow_left
  have hsh0 : lucasU params (q * lucasURestrictedPeriod params m) ≡
      (lucasU params (lucasURestrictedPeriod params m + 1)) ^ q * lucasU params 0
      [ZMOD (m : ℤ)] := by
    simpa using lucasU_shift_modEq params m 0 q hm hcop
  have hz : lucasU params s ≡ 0 [ZMOD (m : ℤ)] := by
    rw [hq, mul_comm (lucasURestrictedPeriod params m) q]
    rw [lucasU_zero] at hsh0
    simpa using hsh0
  have hzero : (m : ℤ) ∣ lucasU params s := by
    have hd := Int.modEq_iff_dvd.mp hz
    simpa using hd
  have hcopU : lucasU params (s + 1) ≡
      (lucasU params (lucasURestrictedPeriod params m + 1)) ^ q [ZMOD (m : ℤ)] := by
    have hsh1 := lucasU_shift_modEq params m 1 q hm hcop
    rw [lucasU_one] at hsh1
    have hidx : s + 1 = 1 + q * lucasURestrictedPeriod params m := by
      rw [hq]; ring
    rw [hidx]
    simpa using hsh1
  exact ⟨hzero, isCoprime_of_modEq _ _ _ hcopU.symm hMq⟩

private theorem restricted_dvd_of_mem (params : LucasSequenceParams) (m s : ℕ)
    (hm : 0 < m) (hcop : IsCoprime (m : ℤ) params.q)
    (hzero : (m : ℤ) ∣ lucasU params s)
    (hcm : IsCoprime (lucasU params (s + 1)) (m : ℤ)) :
    lucasURestrictedPeriod params m ∣ s := by
  obtain ⟨-, hρpos, -, -⟩ :=
    lucasUPeriod_isPeriod_of_secondOrder params m hm hcop _ (lucasU_add_two params)
  have hM : IsCoprime (lucasU params (lucasURestrictedPeriod params m + 1)) (m : ℤ) := by
    obtain ⟨-, -, hM⟩ := Nat.sInf_mem (restricted_nonempty_of_pos params m hρpos)
    exact hM
  obtain ⟨q, r, hqr, hrlt⟩ : ∃ q r,
      lucasURestrictedPeriod params m * q + r = s ∧
        r < lucasURestrictedPeriod params m :=
    ⟨s / lucasURestrictedPeriod params m, s % lucasURestrictedPeriod params m,
      Nat.div_add_mod s (lucasURestrictedPeriod params m), Nat.mod_lt _ hρpos⟩
  have hr0 : r = 0 := by
    by_contra hrne
    have hrpos : 0 < r := Nat.pos_of_ne_zero hrne
    have hMq : IsCoprime ((lucasU params (lucasURestrictedPeriod params m + 1)) ^ q)
        (m : ℤ) := hM.pow_left
    have hUr : lucasU params s ≡
        (lucasU params (lucasURestrictedPeriod params m + 1)) ^ q *
          lucasU params r [ZMOD (m : ℤ)] := by
      have hsh := lucasU_shift_modEq params m r q hm hcop
      have hidx : s = r + q * lucasURestrictedPeriod params m := by
        rw [← hqr]; ring
      rw [hidx]
      exact hsh
    have hzero_r : (m : ℤ) ∣ lucasU params r := by
      have hd : (m : ℤ) ∣ (lucasU params (lucasURestrictedPeriod params m + 1)) ^ q *
          lucasU params r := by
        have hsub := Int.modEq_iff_dvd.mp hUr
        have hadd := dvd_add hzero hsub
        rwa [add_sub_cancel] at hadd
      have hd' : (m : ℤ) ∣ lucasU params r *
          (lucasU params (lucasURestrictedPeriod params m + 1)) ^ q := by
        rw [mul_comm]
        exact hd
      exact hMq.symm.dvd_of_dvd_mul_right hd'
    have hcop_r : IsCoprime (lucasU params (r + 1)) (m : ℤ) := by
      have hUs : lucasU params (s + 1) ≡
          (lucasU params (lucasURestrictedPeriod params m + 1)) ^ q *
            lucasU params (r + 1) [ZMOD (m : ℤ)] := by
        have hsh := lucasU_shift_modEq params m (r + 1) q hm hcop
        have hidx : s + 1 = r + 1 + q * lucasURestrictedPeriod params m := by
          rw [← hqr]; ring
        rw [hidx]
        exact hsh
      have hprod := isCoprime_of_modEq _ _ _ hUs hcm
      exact hprod.of_mul_left_right
    have hle : lucasURestrictedPeriod params m ≤ r :=
      lucasURestrictedPeriod_le_of_return params m _ hrpos hzero_r hcop_r
    omega
  exact ⟨q, by rw [← hqr, hr0, add_zero]⟩

private theorem isCoprime_lcm_iff (x : ℤ) (a b : ℕ) :
    IsCoprime x ((Nat.lcm a b : ℕ) : ℤ) ↔
      IsCoprime x (a : ℤ) ∧ IsCoprime x (b : ℤ) := by
  constructor
  · intro h
    have ha : (a : ℤ) ∣ ((Nat.lcm a b : ℕ) : ℤ) := by
      exact_mod_cast Nat.dvd_lcm_left a b
    have hb : (b : ℤ) ∣ ((Nat.lcm a b : ℕ) : ℤ) := by
      exact_mod_cast Nat.dvd_lcm_right a b
    exact ⟨h.of_isCoprime_of_dvd_right ha, h.of_isCoprime_of_dvd_right hb⟩
  · intro h
    have hmul : IsCoprime x ((a : ℤ) * b) := h.1.mul_right h.2
    have hdvd : ((Nat.lcm a b : ℕ) : ℤ) ∣ (a : ℤ) * b := by
      exact_mod_cast Nat.lcm_dvd_mul a b
    exact hmul.of_isCoprime_of_dvd_right hdvd

private theorem lucasURestrictedPeriod_lcm_of_pos (params : LucasSequenceParams) (a b : ℕ)
    (ha : 0 < a) (hb : 0 < b) :
    lucasURestrictedPeriod params (Nat.lcm a b) =
      Nat.lcm (lucasURestrictedPeriod params a) (lucasURestrictedPeriod params b) := by
  by_cases hca : IsCoprime (a : ℤ) params.q
  · by_cases hcb : IsCoprime (b : ℤ) params.q
    · obtain ⟨-, hρapos, -, -⟩ :=
        lucasUPeriod_isPeriod_of_secondOrder params a ha hca _ (lucasU_add_two params)
      obtain ⟨-, hρbpos, -, -⟩ :=
        lucasUPeriod_isPeriod_of_secondOrder params b hb hcb _ (lucasU_add_two params)
      have hlcmpos : 0 < Nat.lcm (lucasURestrictedPeriod params a)
          (lucasURestrictedPeriod params b) := Nat.lcm_pos hρapos hρbpos
      have hmemL : (Nat.lcm (lucasURestrictedPeriod params a)
          (lucasURestrictedPeriod params b)) ∈ {s : ℕ | 0 < s ∧
            ((Nat.lcm a b : ℕ) : ℤ) ∣ lucasU params s ∧
            IsCoprime (lucasU params (s + 1)) ((Nat.lcm a b : ℕ) : ℤ)} := by
        have hma := restricted_mem_of_dvd params a _ ha hca
          (Nat.dvd_lcm_left (lucasURestrictedPeriod params a)
            (lucasURestrictedPeriod params b))
        have hmb := restricted_mem_of_dvd params b _ hb hcb
          (Nat.dvd_lcm_right (lucasURestrictedPeriod params a)
            (lucasURestrictedPeriod params b))
        refine ⟨hlcmpos, ?_, ?_⟩
        · rw [int_dvd_lcm_iff]
          exact ⟨hma.1, hmb.1⟩
        · rw [isCoprime_lcm_iff]
          exact ⟨hma.2, hmb.2⟩
      have hle : lucasURestrictedPeriod params (Nat.lcm a b) ≤
          Nat.lcm (lucasURestrictedPeriod params a)
            (lucasURestrictedPeriod params b) :=
        Nat.sInf_le hmemL
      have hmemρ : lucasURestrictedPeriod params (Nat.lcm a b) ∈ {s : ℕ | 0 < s ∧
          ((Nat.lcm a b : ℕ) : ℤ) ∣ lucasU params s ∧
          IsCoprime (lucasU params (s + 1)) ((Nat.lcm a b : ℕ) : ℤ)} :=
        Nat.sInf_mem ⟨_, hmemL⟩
      obtain ⟨hρLpos, hρLdvd, hρLcop⟩ := hmemρ
      have hρLa : lucasURestrictedPeriod params a ∣
          lucasURestrictedPeriod params (Nat.lcm a b) := by
        apply restricted_dvd_of_mem params a _ ha hca
        · rw [int_dvd_lcm_iff] at hρLdvd
          exact hρLdvd.1
        · rw [isCoprime_lcm_iff] at hρLcop
          exact hρLcop.1
      have hρLb : lucasURestrictedPeriod params b ∣
          lucasURestrictedPeriod params (Nat.lcm a b) := by
        apply restricted_dvd_of_mem params b _ hb hcb
        · rw [int_dvd_lcm_iff] at hρLdvd
          exact hρLdvd.2
        · rw [isCoprime_lcm_iff] at hρLcop
          exact hρLcop.2
      have hge : Nat.lcm (lucasURestrictedPeriod params a)
          (lucasURestrictedPeriod params b) ≤
          lucasURestrictedPeriod params (Nat.lcm a b) :=
        Nat.le_of_dvd hρLpos (Nat.lcm_dvd hρLa hρLb)
      exact le_antisymm hle hge
    · have hb0 := lucasURestrictedPeriod_eq_zero_of_not_coprime params b hcb
      have hLcop : ¬ IsCoprime ((Nat.lcm a b : ℕ) : ℤ) params.q := by
        intro hLc
        have hdvd : (b : ℤ) ∣ ((Nat.lcm a b : ℕ) : ℤ) := by
          exact_mod_cast Nat.dvd_lcm_right a b
        exact hcb (hLc.of_isCoprime_of_dvd_left hdvd)
      have hL0 :=
        lucasURestrictedPeriod_eq_zero_of_not_coprime params (Nat.lcm a b) hLcop
      rw [hL0, hb0, Nat.lcm_zero_right]
  · have ha0 := lucasURestrictedPeriod_eq_zero_of_not_coprime params a hca
    have hLcop : ¬ IsCoprime ((Nat.lcm a b : ℕ) : ℤ) params.q := by
      intro hLc
      have hdvd : (a : ℤ) ∣ ((Nat.lcm a b : ℕ) : ℤ) := by
        exact_mod_cast Nat.dvd_lcm_left a b
      exact hca (hLc.of_isCoprime_of_dvd_left hdvd)
    have hL0 :=
      lucasURestrictedPeriod_eq_zero_of_not_coprime params (Nat.lcm a b) hLcop
    rw [hL0, ha0, Nat.lcm_zero_left]

private theorem lucasURestrictedPeriod_dvd_restricted_zero
    (params : LucasSequenceParams) (k : ℕ) :
    lucasURestrictedPeriod params k ∣ lucasURestrictedPeriod params 0 := by
  by_cases hk0 : k = 0
  · subst hk0
    exact dvd_rfl
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
    by_cases hcop : IsCoprime (k : ℤ) params.q
    · by_cases hρ0 : lucasURestrictedPeriod params 0 = 0
      · rw [hρ0]
        exact dvd_zero _
      · have hρ0pos : 0 < lucasURestrictedPeriod params 0 := Nat.pos_of_ne_zero hρ0
        obtain ⟨-, h0dvd, h0cop⟩ :=
          Nat.sInf_mem (restricted_nonempty_of_pos params 0 hρ0pos)
        have h0dvd' : ((0 : ℕ) : ℤ) ∣
            lucasU params (lucasURestrictedPeriod params 0) := h0dvd
        have h0cop' : IsCoprime
            (lucasU params (lucasURestrictedPeriod params 0 + 1)) ((0 : ℕ) : ℤ) :=
          h0cop
        simp only [Nat.cast_zero, zero_dvd_iff] at h0dvd'
        simp only [Nat.cast_zero, isCoprime_zero_right] at h0cop'
        have hkdiv : (k : ℤ) ∣ lucasU params (lucasURestrictedPeriod params 0) := by
          rw [h0dvd']
          exact dvd_zero _
        have hUcop : IsCoprime
            (lucasU params (lucasURestrictedPeriod params 0 + 1)) (k : ℤ) :=
          isCoprime_of_isUnit _ _ h0cop'
        exact restricted_dvd_of_mem params k _ hkpos hcop hkdiv hUcop
    · have hk0' := lucasURestrictedPeriod_eq_zero_of_not_coprime params k hcop
      have hρ0 := lucasURestrictedPeriod_eq_zero_of_not_coprime params 0 (by
        intro h0
        rw [Nat.cast_zero, isCoprime_zero_left] at h0
        exact hcop (isCoprime_of_isUnit _ _ h0).symm)
      rw [hk0', hρ0]

private theorem lucasUPeriod_iterate_lcm (params : LucasSequenceParams) (m n : ℕ)
    (i : ℕ) (hi : 1 ≤ i) :
    (lucasUPeriod params)^[i] (Nat.lcm m n) =
      Nat.lcm ((lucasUPeriod params)^[i] m) ((lucasUPeriod params)^[i] n) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  simp only [Nat.succ_eq_add_one]
  clear hi
  induction j with
  | zero =>
    change (lucasUPeriod params)^[1] (Nat.lcm m n) =
      Nat.lcm ((lucasUPeriod params)^[1] m) ((lucasUPeriod params)^[1] n)
    simp only [Function.iterate_one]
    exact lucasUPeriod_lcm_uncond params m n
  | succ j ih =>
    have key : ∀ x, (lucasUPeriod params)^[j+1+1] x =
        lucasUPeriod params ((lucasUPeriod params)^[j+1] x) := fun x =>
      Function.iterate_succ_apply' _ (j+1) x
    simp only [key, ih]
    exact lucasUPeriod_lcm_uncond _ _ _

private theorem lucasURestrictedPeriod_iterate_lcm (params : LucasSequenceParams) (m n : ℕ)
    (hm : 0 < m) (hn : 0 < n) (i : ℕ) (hi : 1 ≤ i) :
    (lucasURestrictedPeriod params)^[i] (Nat.lcm m n) =
      Nat.lcm ((lucasURestrictedPeriod params)^[i] m)
        ((lucasURestrictedPeriod params)^[i] n) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  simp only [Nat.succ_eq_add_one]
  clear hi
  induction j with
  | zero =>
    change (lucasURestrictedPeriod params)^[1] (Nat.lcm m n) =
      Nat.lcm ((lucasURestrictedPeriod params)^[1] m)
        ((lucasURestrictedPeriod params)^[1] n)
    simp only [Function.iterate_one]
    exact lucasURestrictedPeriod_lcm_of_pos params m n hm hn
  | succ j ih =>
    have key : ∀ x, (lucasURestrictedPeriod params)^[j+1+1] x =
        lucasURestrictedPeriod params ((lucasURestrictedPeriod params)^[j+1] x) :=
      fun x => Function.iterate_succ_apply' _ (j+1) x
    simp only [key, ih]
    by_cases ha : (lucasURestrictedPeriod params)^[j+1] m = 0
    · rw [ha, Nat.lcm_zero_left, Nat.lcm_eq_left
        (lucasURestrictedPeriod_dvd_restricted_zero params
          ((lucasURestrictedPeriod params)^[j+1] n))]
    · by_cases hb : (lucasURestrictedPeriod params)^[j+1] n = 0
      · rw [hb, Nat.lcm_zero_right, Nat.lcm_eq_right
          (lucasURestrictedPeriod_dvd_restricted_zero params
            ((lucasURestrictedPeriod params)^[j+1] m))]
      · exact lucasURestrictedPeriod_lcm_of_pos _ _ _
          (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)

/-- **Periods of Lucas sequences modulo a least common multiple.** Let $U$ be the Lucas sequence
with integer parameters $P$ and $Q \neq 0$, and write $\pi(m)$ and $\rho(m)$ for its period and
restricted period modulo $m$.
For each natural modulus $k$, $\pi(k)$ is the least positive $t$ with $k\mid U_t$ and
$k\mid(U_{t+1}-1)$, and $\rho(k)$ is the least positive $t$ with $k\mid U_t$ and
$\gcd(U_{t+1},k)=1$. Each map returns $0$ if no such $t$ exists; at $k=0$, $0\mid z$ means $z=0$.
Let $m$ and $n$ be positive integers with $\gcd(mn, Q) = 1$. Then
$\pi(\operatorname{lcm}(m, n)) = \operatorname{lcm}(\pi(m), \pi(n))$ and
$\rho(\operatorname{lcm}(m, n)) = \operatorname{lcm}(\rho(m), \rho(n))$, and for every $i \ge 1$
the $i$-fold iterates $\pi^i$ and $\rho^i$ of the maps $k \mapsto \pi(k)$ and $k \mapsto \rho(k)$
satisfy $\pi^i(\operatorname{lcm}(m, n)) = \operatorname{lcm}(\pi^i(m), \pi^i(n))$ and
$\rho^i(\operatorname{lcm}(m, n)) = \operatorname{lcm}(\rho^i(m), \rho^i(n))$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 1.2
(`integers-2024-A36-thm-1-2`). -/
public theorem lucasUPeriod_lcm (params : LucasSequenceParams) (m n : ℕ)
    (hm : 0 < m) (hn : 0 < n) (hmn : IsCoprime ((m * n : ℕ) : ℤ) params.q) :
    lucasUPeriod params (Nat.lcm m n) =
        Nat.lcm (lucasUPeriod params m) (lucasUPeriod params n) ∧
    lucasURestrictedPeriod params (Nat.lcm m n) =
        Nat.lcm (lucasURestrictedPeriod params m) (lucasURestrictedPeriod params n) ∧
    ∀ i, 1 ≤ i →
      (lucasUPeriod params)^[i] (Nat.lcm m n) =
          Nat.lcm ((lucasUPeriod params)^[i] m) ((lucasUPeriod params)^[i] n) ∧
      (lucasURestrictedPeriod params)^[i] (Nat.lcm m n) =
          Nat.lcm ((lucasURestrictedPeriod params)^[i] m)
            ((lucasURestrictedPeriod params)^[i] n) := by
  -- Retain the source hypothesis even though the argument does not require it.
  have _ := hmn
  refine ⟨lucasUPeriod_lcm_uncond params m n,
    lucasURestrictedPeriod_lcm_of_pos params m n hm hn, fun i hi => ?_⟩
  exact ⟨lucasUPeriod_iterate_lcm params m n i hi,
    lucasURestrictedPeriod_iterate_lcm params m n hm hn i hi⟩

end

end MetaMathlibExt
