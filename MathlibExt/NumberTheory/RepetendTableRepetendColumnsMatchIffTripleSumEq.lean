/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import MathlibExt.NumberTheory.RepetendTable.DigitDifference


/-!
# Class B matched columns of repetend tables

The residue-sum condition characterizes the two pairs of matched columns for prime powers.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Theorem 4.
-/

namespace MetaMathlibExt

@[expose] public section

private lemma row_eq_power (p k a b c : ℕ) (hp : p.Prime) (ha : 0 < a)
    (hpL : p % (12 * a + 6) = 1) (hb : orderOf (b : ZMod (p ^ k)) = 12 * a + 6)
    (hcn : c < p ^ k) (hc : orderOf (c : ZMod (p ^ k)) = 12 * a + 6) :
    ∃ i < 12 * a + 6, Nat.Coprime i (12 * a + 6) ∧ b ^ i % (p ^ k) = c := by
  classical
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hp2 : p ≠ 2 := by
    intro h
    subst p
    have : 2 % (12 * a + 6) = 2 := Nat.mod_eq_of_lt (by omega)
    omega
  let := ZMod.isCyclic_units_of_prime_pow p hp hp2 k
  have hbu : IsUnit (b : ZMod (p ^ k)) := (orderOf_pos_iff.mp (by rw [hb]; omega)).isUnit
  have hcu : IsUnit (c : ZMod (p ^ k)) := (orderOf_pos_iff.mp (by rw [hc]; omega)).isUnit
  have hub : orderOf hbu.unit = 12 * a + 6 := by
    rw [← orderOf_injective _ Units.coeHom_injective, Units.coeHom_apply, hbu.unit_spec, hb]
  have huc : orderOf hcu.unit = 12 * a + 6 := by
    rw [← orderOf_injective _ Units.coeHom_injective, Units.coeHom_apply, hcu.unit_spec, hc]
  have heq : Subgroup.zpowers hcu.unit = Subgroup.zpowers hbu.unit :=
    IsCyclic.subgroup_eq_iff_card_eq.mpr (by rw [Nat.card_zpowers, Nat.card_zpowers, hub, huc])
  have hmem : hcu.unit ∈ Subgroup.zpowers hbu.unit := heq ▸ Subgroup.mem_zpowers hcu.unit
  obtain ⟨i, hi, hiu⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hmem)
  have hiL : i < 12 * a + 6 := by simpa only [Finset.mem_range, hub] using hi
  have hgcd : Nat.gcd (12 * a + 6) i = 1 := by
    have hord := congrArg orderOf hiu
    rw [orderOf_pow, hub, huc] at hord
    have hgpos : 0 < Nat.gcd (12 * a + 6) i := Nat.gcd_pos_of_pos_left i (by omega)
    have hdiv := Nat.mul_div_cancel' (Nat.gcd_dvd_left (12 * a + 6) i)
    rw [hord] at hdiv
    nlinarith
  refine ⟨i, hiL, Nat.coprime_iff_gcd_eq_one.mpr (by rwa [Nat.gcd_comm]), ?_⟩
  have hcast := congrArg (fun u : (ZMod (p ^ k))ˣ => (u : ZMod (p ^ k))) hiu
  simp only [Units.val_pow_eq_pow_val, hbu.unit_spec, hcu.unit_spec] at hcast
  rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hcn] at hcast
  exact hcast

private lemma row_digit_relations (p k a c : ℕ) (hp : p.Prime) (hk : 0 < k)
    (hpL : p % (12 * a + 6) = 1) (hc₁ : 1 ≤ c) (hcn : c < p ^ k)
    (hcop : Nat.Coprime c (p ^ k)) (hc : orderOf (c : ZMod (p ^ k)) = 12 * a + 6) :
    let n := p ^ k
    let m := 2 * a + 1
    let t := c + c ^ (2 * m + 1) % n + c ^ (4 * m + 1) % n
    let d := fun j => c ^ (j + 1) / n % c
    d (2 * m) ≤ d m ∧ d (4 * m) ≤ d (5 * m) ∧
      (t / n = 1 ↔ d m = d (2 * m)) ∧ (t / n = 1 ↔ d (4 * m) = d (5 * m)) := by
  intro n m t d
  have hn : 0 < n := pow_pos hp.pos k
  let : NeZero n := ⟨hn.ne'⟩
  let : Fact (1 < n) := ⟨Nat.one_lt_pow hk.ne' hp.one_lt⟩
  have hpgt : 3 < p := by
    by_contra! hsmall
    have := hp.two_le
    have hmod : p % (12 * a + 6) = p := Nat.mod_eq_of_lt (by omega : p < 12 * a + 6)
    omega
  have hm : 0 < m := by dsimp [m]; omega
  have hL : 12 * a + 6 = 6 * m := by dsimp [m]; omega
  let A : ZMod n := (c : ZMod n) ^ m
  have hA : orderOf A = 6 := by
    dsimp only [A]
    rw [orderOf_pow_of_dvd hm.ne' (by rw [hc, hL]; exact dvd_mul_left m 6), hc, hL,
      Nat.mul_div_cancel _ hm]
  have hquad : A - A ^ 2 = 1 := sub_sq_eq_one_of_orderOf_eq_six hp hpgt hk hA
  have h3 : A ^ 3 = -1 := by linear_combination -(A + 1) * hquad
  have h4 : A ^ 4 = -A := by rw [show 4 = 3 + 1 by decide, pow_succ, h3]; ring
  have h5 : A ^ 5 = A ^ 4 + 1 := by
    rw [show 5 = 4 + 1 by decide, pow_succ, h4]
    linear_combination hquad
  let R := fun j => c ^ j % n
  have hv (j : ℕ) : ((c : ZMod n) ^ j).val = R j := by
    rw [← Nat.cast_pow, ZMod.val_natCast]
  have hpow (j : ℕ) : (c : ZMod n) ^ (j * m) = A ^ j := by
    rw [mul_comm j m, pow_mul]
  have hu : IsUnit (c : ZMod n) := (ZMod.isUnit_iff_coprime _ _).mpr hcop
  have hRpos (j : ℕ) : 0 < R j := by
    apply Nat.pos_of_ne_zero
    intro h
    apply (hu.pow j).ne_zero
    rw [← ZMod.natCast_zmod_val ((c : ZMod n) ^ j), hv, h, Nat.cast_zero]
  have hRlt (j : ℕ) : R j < n := Nat.mod_lt _ hn
  have hres (j l : ℕ) (h : (c : ZMod n) ^ j = (c : ZMod n) ^ l + 1) :
      R j = R l + 1 := by
    have he := congrArg ZMod.val h
    rw [ZMod.val_add, hv, hv, ZMod.val_one] at he
    have hlt : R l + 1 < n := by
      by_contra! hlt
      have heq : R l + 1 = n := by have := hRlt l; omega
      rw [heq, Nat.mod_self] at he
      have := hRpos j
      omega
    simpa only [Nat.mod_eq_of_lt hlt] using he
  have h12 : R m = R (2 * m) + 1 := hres m (2 * m) (by
    rw [hpow 2]
    change A = A ^ 2 + 1
    linear_combination hquad)
  have h45 : R (5 * m) = R (4 * m) + 1 :=
    hres (5 * m) (4 * m) (by rw [hpow 5, hpow 4]; exact h5)
  have hneg : (c : ZMod n) ^ (4 * m + 1) = -((c : ZMod n) ^ (m + 1)) := by
    rw [pow_succ, hpow 4, h4, pow_succ]
    ring
  have hsum : R (4 * m + 1) + R (m + 1) = n := by
    have h := congrArg ZMod.val hneg
    let : NeZero ((c : ZMod n) ^ (m + 1)) := ⟨(hu.pow _).ne_zero⟩
    rw [ZMod.val_neg_of_ne_zero, hv, hv] at h
    have := hRlt (m + 1)
    omega
  have hneg' : (c : ZMod n) ^ (5 * m + 1) = -((c : ZMod n) ^ (2 * m + 1)) := by
    rw [pow_succ, hpow 5, h5, h4, pow_succ, hpow 2]
    linear_combination -(c : ZMod n) * hquad
  have hsum' : R (5 * m + 1) + R (2 * m + 1) = n := by
    have h := congrArg ZMod.val hneg'
    let : NeZero ((c : ZMod n) ^ (2 * m + 1)) := ⟨(hu.pow _).ne_zero⟩
    rw [ZMod.val_neg_of_ne_zero, hv, hv] at h
    have := hRlt (2 * m + 1)
    omega
  have hd12 := repetend_digit_sub_eq n c 1 1 (2 * m) m hn hcop
  have hd45 := repetend_digit_sub_eq n c 1 1 (4 * m) (5 * m) hn hcop
  simp only [one_mul, mul_one, pow_one] at hd12 hd45
  have hmodc : c % n = c := Nat.mod_eq_of_lt hcn
  rw [hmodc] at hd12 hd45
  change (n : ℤ) * ((d m : ℤ) - d (2 * m)) =
    (c : ℤ) * R m - R (m + 1) - (c : ℤ) * R (2 * m) + R (2 * m + 1) at hd12
  change (n : ℤ) * ((d (5 * m) : ℤ) - d (4 * m)) =
    (c : ℤ) * R (5 * m) - R (5 * m + 1) - (c : ℤ) * R (4 * m) + R (4 * m + 1) at hd45
  have he12 : (n : ℤ) * ((d m : ℤ) - d (2 * m) + 1) = t := by
    simp only [t, Nat.cast_add]
    rw [h12, Nat.cast_add, Nat.cast_one] at hd12
    have hs : (R (4 * m + 1) : ℤ) + R (m + 1) = n := by exact_mod_cast hsum
    linear_combination hd12 - hs
  have he45 : (n : ℤ) * ((d (5 * m) : ℤ) - d (4 * m) + 1) = t := by
    simp only [t, Nat.cast_add]
    rw [h45, Nat.cast_add, Nat.cast_one] at hd45
    have hs : (R (5 * m + 1) : ℤ) + R (2 * m + 1) = n := by exact_mod_cast hsum'
    linear_combination hd45 - hs
  have ht : 0 < (t : ℤ) := by
    have hpos : 0 < t := by dsimp [t]; omega
    exact_mod_cast hpos
  have hn' : 0 < (n : ℤ) := by exact_mod_cast hn
  have hle12 : d (2 * m) ≤ d m := by
    by_contra! h
    have : (d m : ℤ) - d (2 * m) + 1 ≤ 0 := by omega
    nlinarith
  have hle45 : d (4 * m) ≤ d (5 * m) := by
    by_contra! h
    have : (d (5 * m) : ℤ) - d (4 * m) + 1 ≤ 0 := by omega
    nlinarith
  have ht12 : t = n * (d m - d (2 * m) + 1) := by
    apply Int.natCast_inj.mp
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hle12, Nat.cast_one] using he12.symm
  have ht45 : t = n * (d (5 * m) - d (4 * m) + 1) := by
    apply Int.natCast_inj.mp
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hle45, Nat.cast_one] using he45.symm
  refine ⟨hle12, hle45, ?_, ?_⟩
  · rw [ht12, Nat.mul_div_cancel_left _ hn]
    omega
  · rw [ht45, Nat.mul_div_cancel_left _ hn]
    omega

private lemma power_triple_sum (n m b i : ℕ) (hb : orderOf (b : ZMod n) = 6 * m)
    (hi : Nat.Coprime i (6 * m)) :
    b ^ i % n + (b ^ i % n) ^ (2 * m + 1) % n + (b ^ i % n) ^ (4 * m + 1) % n =
      b ^ i % n + b ^ (i + 2 * m) % n + b ^ (i + 4 * m) % n := by
  have hi3 : Nat.Coprime i 3 := hi.of_dvd_right ⟨2 * m, by ring⟩
  have hi0 : i % 3 ≠ 0 := by
    intro h
    have hbad := hi3.of_dvd_left (Nat.dvd_of_mod_eq_zero h)
    norm_num at hbad
  have hir : i % 3 = 1 ∨ i % 3 = 2 := by have := Nat.mod_lt i (by decide : 0 < 3); omega
  have hperiod : (b : ZMod n) ^ (6 * m) = 1 := hb ▸ pow_orderOf_eq_one (b : ZMod n)
  have hshift (r : ℕ) (h : i % 3 = r) :
      i * (2 * m + 1) ≡ i + 2 * m * r [MOD 6 * m] := by
    have he : i ≡ r [MOD 3] := by simpa only [h] using (Nat.mod_modEq i 3).symm
    have hm := he.mul_left' (2 * m)
    have hmi : 2 * m * i ≡ 2 * m * r [MOD 6 * m] := by convert hm using 1; ring
    convert hmi.add_left i using 1; ring
  have hshift' (r : ℕ) (h : i % 3 = r) :
      i * (4 * m + 1) ≡ i + 4 * m * r [MOD 6 * m] := by
    have he : i ≡ r [MOD 3] := by simpa only [h] using (Nat.mod_modEq i 3).symm
    have hm := he.mul_left' (2 * m)
    have hmi : 2 * m * i ≡ 2 * m * r [MOD 6 * m] := by convert hm using 1; ring
    convert (hmi.mul_left 2).add_left i using 1 <;> ring
  have hpow (j l : ℕ) (h : j ≡ l [MOD 6 * m]) : b ^ j % n = b ^ l % n := by
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp (by
      simpa only [Nat.cast_pow] using pow_eq_pow_of_modEq h hperiod)
  rw [← Nat.pow_mod, ← Nat.pow_mod, ← pow_mul, ← pow_mul]
  rcases hir with hir | hir
  · rw [hpow _ _ (hshift 1 hir), hpow _ _ (hshift' 1 hir), mul_one, mul_one]
  · have hwrap : i + 4 * m * 2 ≡ i + 2 * m [MOD 6 * m] := by
      rw [show i + 4 * m * 2 = i + 2 * m + 1 * (6 * m) by ring,
        Nat.add_mul_modulus_modEq_iff]
    rw [hpow _ _ (hshift 2 hir), hpow _ _ ((hshift' 2 hir).trans hwrap),
      show 2 * m * 2 = 4 * m by ring]
    omega

private lemma columns_eq_iff (B : Finset ℕ) (f g : ℕ → ℕ) (h : ∀ c ∈ B, f c ≤ g c) :
    B.val.map f = B.val.map g ↔ ∀ c ∈ B, f c = g c := by
  constructor
  · intro he
    have hs : ∑ c ∈ B, f c = ∑ c ∈ B, g c := by
      simpa only [Finset.sum_eq_multiset_sum] using congrArg Multiset.sum he
    exact (Finset.sum_eq_sum_iff_of_le h).mp hs
  · intro he
    exact Multiset.map_congr rfl fun c hc => he c (Finset.mem_val.mp hc)

/-- **Class B matched columns of repetend tables.** Let $a \ge 1$ and $L = 12a + 6$, let $p$ be a
prime with $p \equiv 1 \pmod L$, let $k \ge 1$ and $n = p^k$, and let $b$ be a natural number of
multiplicative order $L$ modulo $n$; write $b_i = b^i \bmod n$. Let the rows be the integers $c$
with $1 \le c < n$, $\gcd(c, n) = 1$ and multiplicative order $L$ modulo $n$, and let column $j$
be the multiset of the digits $\lfloor c^{j+1}/n \rfloor \bmod c$ over these rows. Then
$\lfloor (b_i + b_{i + L/3} + b_{i + 2L/3})/n \rfloor = 1$ for every $0 \le i < L$ coprime to $L$
if and only if columns $2a + 1$ and $4a + 2$ are equal and columns $8a + 4$ and $10a + 5$ are
equal.

The proportion conjectured in the source is not stated here.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Theorem 4 (`integers-2025-A26-thm-4`). -/
public theorem repetend_columns_match_iff_triple_sum_eq (p k a b : ℕ) (hp : p.Prime)
    (hk : 0 < k) (ha : 0 < a) (hpL : p % (12 * a + 6) = 1)
    (hb : orderOf (b : ZMod (p ^ k)) = 12 * a + 6) :
    let n := p ^ k
    let L := 12 * a + 6
    let B := (Finset.Ico 1 n).filter fun c => Nat.Coprime c n ∧ orderOf (c : ZMod n) = L
    let C : ℕ → Multiset ℕ := fun j => B.val.map fun c => c ^ (j + 1) / n % c
    (∀ i < L, Nat.Coprime i L →
        (b ^ i % n + b ^ (i + L / 3) % n + b ^ (i + 2 * L / 3) % n) / n = 1) ↔
      (C (2 * a + 1) = C (4 * a + 2) ∧ C (8 * a + 4) = C (10 * a + 5))
    := by
  intro n L B C
  classical
  let m := 2 * a + 1
  let d := fun c j => c ^ (j + 1) / n % c
  let T := fun c => (c + c ^ (2 * m + 1) % n + c ^ (4 * m + 1) % n) / n = 1
  have hL : L = 6 * m := by dsimp [L, m]; omega
  have hL3 : L / 3 = 2 * m := by dsimp [L, m]; omega
  have hL23 : 2 * L / 3 = 4 * m := by dsimp [L, m]; omega
  have hrel (c : ℕ) (hcB : c ∈ B) :
      d c (2 * m) ≤ d c m ∧ d c (4 * m) ≤ d c (5 * m) ∧
        (T c ↔ d c m = d c (2 * m)) ∧ (T c ↔ d c (4 * m) = d c (5 * m)) := by
    obtain ⟨hcI, hcop, hc⟩ := Finset.mem_filter.mp hcB
    exact row_digit_relations p k a c hp hk hpL (Finset.mem_Ico.mp hcI).1
      (Finset.mem_Ico.mp hcI).2 hcop hc
  have hcols1 : C m = C (2 * m) ↔ ∀ c ∈ B, d c m = d c (2 * m) := by
    have he := columns_eq_iff B (fun c => d c (2 * m)) (fun c => d c m)
      (fun c hc => (hrel c hc).1)
    simpa only [eq_comm] using he
  have hcols2 : C (4 * m) = C (5 * m) ↔ ∀ c ∈ B, d c (4 * m) = d c (5 * m) :=
    columns_eq_iff B _ _ (fun c hc => (hrel c hc).2.1)
  have hpow (i : ℕ) (hi : Nat.Coprime i L) :
      T (b ^ i % n) ↔
        (b ^ i % n + b ^ (i + L / 3) % n + b ^ (i + 2 * L / 3) % n) / n = 1 := by
    dsimp only [T]
    rw [power_triple_sum n m b i (hb.trans hL) (by rwa [hL] at hi), hL3, hL23]
  rw [show 4 * a + 2 = 2 * m by dsimp [m]; omega,
    show 8 * a + 4 = 4 * m by dsimp [m]; omega,
    show 10 * a + 5 = 5 * m by dsimp [m]; omega, hcols1, hcols2]
  constructor
  · intro h
    have hT (c : ℕ) (hcB : c ∈ B) : T c := by
      obtain ⟨hcI, _, hc⟩ := Finset.mem_filter.mp hcB
      obtain ⟨i, hi, hicop, hic⟩ := row_eq_power p k a b c hp ha hpL hb
        (Finset.mem_Ico.mp hcI).2 hc
      rw [← hic]
      exact (hpow i hicop).mpr (h i hi hicop)
    exact ⟨fun c hc => (hrel c hc).2.2.1.mp (hT c hc),
      fun c hc => (hrel c hc).2.2.2.mp (hT c hc)⟩
  · rintro ⟨h, _⟩ i _ hi
    have hn : 0 < n := pow_pos hp.pos k
    let : NeZero n := ⟨hn.ne'⟩
    let : Fact (1 < n) := ⟨Nat.one_lt_pow hk.ne' hp.one_lt⟩
    have hu : IsUnit (b : ZMod n) := (orderOf_pos_iff.mp (by rw [hb]; omega)).isUnit
    have hc : orderOf (b ^ i % n : ZMod n) = L := by
      have hcopi : (orderOf (b : ZMod n)).Coprime i := by rw [hb]; exact hi.symm
      rw [ZMod.natCast_mod, Nat.cast_pow, hcopi.orderOf_pow, hb]
    have hcop : Nat.Coprime (b ^ i % n) n :=
      (ZMod.isUnit_iff_coprime _ _).mp
        (by simpa only [ZMod.natCast_mod, Nat.cast_pow] using hu.pow i)
    have hcpos : 1 ≤ b ^ i % n := by
      have hne : b ^ i % n ≠ 0 := by
        intro he
        have hz : (b : ZMod n) ^ i = 0 := by
          rw [← Nat.cast_pow, ← ZMod.natCast_mod, he, Nat.cast_zero]
        exact (hu.pow i).ne_zero hz
      omega
    have hcB : b ^ i % n ∈ B := Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨hcpos, Nat.mod_lt _ hn⟩, hcop, hc⟩
    exact (hpow i hi).mp ((hrel _ hcB).2.2.1.mpr (h _ hcB))


end

end MetaMathlibExt
