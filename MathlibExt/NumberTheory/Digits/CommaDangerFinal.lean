/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Prod
public import MathlibExt.NumberTheory.CommaSequence
import Mathlib.Data.Nat.Log

/-!
# Final values in comma-sequence danger intervals

All numbers in a danger interval below the cutoff have the same leading digit. A candidate
strictly below the cutoff must use this digit and is necessarily the least candidate.
Writing the offset with two base digits gives the exact condition for no such successor.

* Robert Dougherty-Bliss and Natalya Ter-Saakov, *The Comma Sequence is Finite in Other Bases*,
  Journal of Integer Sequences 28 (2025), Article 25.5.5, Lemma 6.
-/

namespace MetaMathlibExt

@[expose] public section

/-- The set `U(b, d)` of minimal `u`'s: `u = (r, s)_b = r b + s` with digits `r, s < b`,
`0 < s` and `r + s < b`, or `r + s = b` and `s < d`; for `d = 1` the condition is
`r + s ≤ b`, `0 < s`.

Source: Robert Dougherty-Bliss and Natalya Ter-Saakov, *The Comma Sequence is Finite in Other
Bases*, Journal of Integer Sequences 28 (2025), Article 25.5.5, Lemma 6 (c), (d). -/
public def commaDangerFinalSet (b d : ℕ) : Finset ℕ :=
  ((Finset.range b ×ˢ Finset.range b).filter fun p =>
      if d = 1 then p.1 + p.2 ≤ b ∧ 0 < p.2
      else (p.1 + p.2 < b ∧ 0 < p.2) ∨ (p.1 + p.2 = b ∧ p.2 < d)).image
    fun p => p.1 * b + p.2

/-- Characteristic values: `U(3, 1) = {1, 2, 4, 5, 7}` and `U(3, 2) = {1, 2, 4, 7}`.

Source: Robert Dougherty-Bliss and Natalya Ter-Saakov, *The Comma Sequence is Finite in Other
Bases*, Journal of Integer Sequences 28 (2025), Article 25.5.5, the example after Lemma 6. -/
public theorem commaDangerFinalSet_three :
    commaDangerFinalSet 3 1 = {1, 2, 4, 5, 7} ∧ commaDangerFinalSet 3 2 = {1, 2, 4, 7} := by
  decide

end

end MetaMathlibExt

namespace MetaMathlibExt
namespace commaDangerFinalProof

-- There is a single possible leading digit throughout the interval below the cutoff.
private theorem msd_of_between {b d k m : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ d) (hdb : d < b)
    (hk : 2 < k) (hlo : d * b ^ k - b ^ 2 ≤ m) (hhi : m < d * b ^ k) :
    commaMsd b m = if d = 1 then b - 1 else d - 1 := by
  by_cases h : d = 1
  · subst d
    simp only [one_mul, ite_true] at hlo hhi ⊢
    let p := b ^ (k - 1)
    have hp : b ^ 2 ≤ p := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow : b ^ k = b * p := by
      dsimp only [p]
      rw [← Nat.pow_succ' (m := b) (n := k - 1), show (k - 1).succ = k by omega]
    have hlast : (b - 1) * p ≤ m := by
      rw [Nat.sub_one_mul, ← hpow]
      omega
    have hple : p ≤ (b - 1) * p := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right p (show 1 ≤ b - 1 by omega)
    have hlog : Nat.log b m = k - 1 :=
      Nat.log_eq_of_pow_le_of_lt_pow (hple.trans hlast) (by
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)])
    rw [commaMsd, hlog]
    apply Nat.div_eq_of_lt_le hlast
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ b), ← hpow]
  · rw [ite_eq_right h]
    have hsq : b ^ 2 ≤ b ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have hlast : (d - 1) * b ^ k ≤ m := by
      rw [Nat.sub_one_mul]
      omega
    have hpow : b ^ k ≤ m := by
      apply le_trans _ hlast
      simpa only [Nat.one_mul] using
        Nat.mul_le_mul_right (b ^ k) (show 1 ≤ d - 1 by omega)
    have hnext : m < b ^ (k + 1) := by
      rw [Nat.pow_succ']
      exact hhi.trans_le (Nat.mul_le_mul_right _ hdb.le)
    rw [commaMsd, Nat.log_eq_of_pow_le_of_lt_pow hpow hnext]
    apply Nat.div_eq_of_lt_le hlast
    rwa [Nat.sub_add_cancel hd]

-- A candidate strictly below the cutoff is already the least candidate.
private theorem nonescaping_iff {b d k u : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ d) (hdb : d < b)
    (hk : 2 < k) (hsq : u ≤ b ^ 2) :
    (IsCommaTerminal b (d * b ^ k - u) ∨
      ∀ m, IsCommaSucc b (d * b ^ k - u) m → d * b ^ k ≤ m) ↔
      u ≤ b * ((d * b ^ k - u) % b) + (if d = 1 then b - 1 else d - 1) := by
  let M := d * b ^ k
  let n := M - u
  let a := n + b * (n % b)
  let e := if d = 1 then b - 1 else d - 1
  change (IsCommaTerminal b n ∨ ∀ m, IsCommaSucc b n m → M ≤ m) ↔ u ≤ b * (n % b) + e
  have hbpow : b ^ 2 ≤ b ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have hbpow' : b ^ k ≤ M := by
    simpa only [M, Nat.one_mul] using Nat.mul_le_mul_right (b ^ k) hd
  have hn : n + u = M := Nat.sub_add_cancel (hsq.trans (hbpow.trans hbpow'))
  have hcut : M - b ^ 2 ≤ n := Nat.sub_le_sub_left hsq M
  have hnpos : 0 < n := by
    have h := Nat.pow_lt_pow_right (by omega : 1 < b) (show 2 < k from hk)
    omega
  have he : e < b := by dsimp only [e]; split <;> omega
  have hbelow (l : ℕ) (hl : a + l < M) : commaMsd b (a + l) = e :=
    msd_of_between hb hd hdb hk (hcut.trans (by dsimp only [a]; omega)) hl
  constructor
  · intro out
    by_contra! neq
    have ht : a + e < M := by dsimp only [a]; omega
    let y : Fin b := ⟨e, he⟩
    have hc : IsCommaCandidate b n y := ⟨by change 0 < a + e; dsimp only [a]; omega, hbelow e ht⟩
    have next : IsCommaSucc b n (a + e) := by
      refine ⟨y, hc, rfl, ?_⟩
      intro z hz hzC
      change z.val < e at hz
      change 0 < a + z.val ∧ commaMsd b (a + z.val) = z.val at hzC
      rw [hbelow z.val (by omega)] at hzC
      omega
    rcases out with hterm | hall
    · exact hterm y hc
    · exact (not_le_of_gt ht) (hall _ next)
  · intro hnonesc
    right
    intro m hm
    by_contra! hm'
    rcases hm with ⟨y, hy, rfl, _⟩
    change a + y.val < M at hm'
    change 0 < a + y.val ∧ commaMsd b (a + y.val) = y.val at hy
    rw [hbelow y.val hm'] at hy
    dsimp only [a] at hm'
    omega

end commaDangerFinalProof
end MetaMathlibExt

namespace MetaMathlibExt
namespace commaDangerFinalProof

-- The cutoff is a multiple of the base. The last digit of the number below it
-- is the digitwise complement of the offset, with no borrow when the offset digit is zero.
private theorem sub_mod_of_dvd {b M u : ℕ} (hb : 0 < b) (hM : b ∣ M) (hu : u ≤ M) :
    (M - u) % b = if u % b = 0 then 0 else b - u % b := by
  let s := u % b
  let y := (M - u) % b
  change y = if s = 0 then 0 else b - s
  have hy : y < b := Nat.mod_lt _ hb
  have hs : s < b := Nat.mod_lt _ hb
  have h : (y + s) % b = 0 := by
    dsimp only [y, s]
    rw [← Nat.add_mod, Nat.sub_add_cancel hu, Nat.mod_eq_zero_of_dvd hM]
  by_cases hlt : y + s < b
  · rw [Nat.mod_eq_of_lt hlt] at h
    rw [ite_eq_left (by omega : s = 0)]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : b ≤ y + s),
      Nat.mod_eq_of_lt (by omega : y + s - b < b)] at h
    rw [ite_eq_right (by omega : s ≠ 0)]
    omega

private theorem digit_conditions_iff {b d r s : ℕ} (hd : 1 ≤ d)
    (hdb : d < b) (hr : r < b) (hs : s < b) (hu : 0 < r * b + s) :
    (r * b + s ≤ b * (if s = 0 then 0 else b - s) + (if d = 1 then b - 1 else d - 1)) ↔
      (if d = 1 then r + s ≤ b ∧ 0 < s
        else (r + s < b ∧ 0 < s) ∨ (r + s = b ∧ s < d)) := by
  let e := if d = 1 then b - 1 else d - 1
  have he : e < b := by dsimp only [e]; split <;> omega
  by_cases hz : s = 0
  · subst s
    simp only [Nat.add_zero, ite_true, Nat.mul_zero, Nat.zero_add, Nat.lt_irrefl, and_false,
      false_or] at hu ⊢
    have hr' : 1 ≤ r := Nat.pos_of_mul_pos_right hu
    have hle : b ≤ r * b := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right b hr'
    change (r * b ≤ e) ↔ _
    constructor
    · intro hc
      exact (not_lt_of_ge (hle.trans hc) he).elim
    · intro hc
      by_cases h : d = 1
      · rw [ite_eq_left h] at hc
        exact hc.elim
      · rw [ite_eq_right h] at hc
        exact (Nat.ne_of_lt hr hc.1).elim
  · rw [ite_eq_right hz, Nat.mul_comm b (b - s), ← not_lt]
    rw [Nat.mul_add_lt_iff_of_lt he hs]
    change (¬ (b - s < r ∨ b - s = r ∧ e < s)) ↔ _
    by_cases hd' : d = 1
    · rw [ite_eq_left hd']
      dsimp only [e]
      rw [ite_eq_left hd']
      omega
    · rw [ite_eq_right hd']
      dsimp only [e]
      rw [ite_eq_right hd']
      omega

-- Division and remainder give the unique two-digit representation of an offset.
private theorem two_digit_unique {b r s r' s' : ℕ} (hs : s < b) (hs' : s' < b)
    (h : r * b + s = r' * b + s') : r = r' ∧ s = s' := by
  have h₁ : ¬ (r * b + s < r' * b + s') := by omega
  have h₂ : ¬ (r' * b + s' < r * b + s) := by omega
  rw [Nat.mul_add_lt_iff_of_lt hs hs'] at h₁
  rw [Nat.mul_add_lt_iff_of_lt hs' hs] at h₂
  omega

end commaDangerFinalProof
end MetaMathlibExt

namespace MetaMathlibExt

open commaDangerFinalProof in
/-- For `1 ≤ d < b` and `k > 2`, the values `u` with `0 < u ≤ b²` such that `d b^k - u` is the
final value of a comma sequence in the interval `[d b^k - b², d b^k)` (it is terminal or its
successor is at least `d b^k`) are exactly `U(b, d)`.

Source: Robert Dougherty-Bliss and Natalya Ter-Saakov, *The Comma Sequence is Finite in Other
Bases*, Journal of Integer Sequences 28 (2025), Article 25.5.5,
Lemma 6 (`jis-2025-25.5.5-lem-6`). -/
public theorem commaDanger_final_iff_mem (b d k u : ℕ) (hb : 2 ≤ b) (hd : 1 ≤ d)
    (hdb : d < b) (hk : 2 < k) :
    (0 < u ∧ u ≤ b ^ 2 ∧ (IsCommaTerminal b (d * b ^ k - u) ∨
        ∀ m, IsCommaSucc b (d * b ^ k - u) m → d * b ^ k ≤ m)) ↔
      u ∈ commaDangerFinalSet b d := by
  let M := d * b ^ k
  let e := if d = 1 then b - 1 else d - 1
  have hb0 : 0 < b := by omega
  have he : e < b := by dsimp only [e]; split <;> omega
  have hsq : b ^ 2 ≤ b ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have hB : b ^ k ≤ M := by
    simpa only [M, Nat.one_mul] using Nat.mul_le_mul_right (b ^ k) hd
  have hM : b ∣ M := by
    refine ⟨d * b ^ (k - 1), ?_⟩
    dsimp only [M]
    conv_lhs => rw [show k = (k - 1).succ by omega, Nat.pow_succ']
    ac_rfl
  let r := u / b
  let s := u % b
  have hs : s < b := Nat.mod_lt _ hb0
  have hrep : r * b + s = u := by
    simpa only [r, s, Nat.mul_comm (u / b) b, Nat.add_comm] using Nat.mod_add_div u b
  have hcond (hu : 0 < u) (hU : u ≤ b ^ 2) (hr : r < b) :
      (IsCommaTerminal b (M - u) ∨ ∀ m, IsCommaSucc b (M - u) m → M ≤ m) ↔
      (if d = 1 then r + s ≤ b ∧ 0 < s
        else (r + s < b ∧ 0 < s) ∨ (r + s = b ∧ s < d)) := by
    rw [nonescaping_iff hb hd hdb hk hU, sub_mod_of_dvd hb0 hM (hU.trans (hsq.trans hB))]
    change (u ≤ b * (if s = 0 then 0 else b - s) + e) ↔ _
    rw [← hrep]
    exact digit_conditions_iff hd hdb hr hs (by rwa [hrep])
  change (0 < u ∧ u ≤ b ^ 2 ∧ (IsCommaTerminal b (M - u) ∨
    ∀ m, IsCommaSucc b (M - u) m → M ≤ m)) ↔ _
  simp only [commaDangerFinalSet, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range]
  constructor
  · rintro ⟨hu, hU, hfinal⟩
    have hbound : u ≤ b * ((M - u) % b) + e :=
      (nonescaping_iff hb hd hdb hk hU).mp hfinal
    have hlt : b * ((M - u) % b) + e < b * b := by
      rw [Nat.mul_comm b ((M - u) % b)]
      exact (Nat.mul_add_lt_iff_of_lt he hb0).2 (Or.inl (Nat.mod_lt _ hb0))
    have hr : r < b := (Nat.div_lt_iff_lt_mul hb0).2 (hbound.trans_lt hlt)
    exact ⟨(r, s), ⟨⟨hr, hs⟩, (hcond hu hU hr).mp hfinal⟩, hrep⟩
  · rintro ⟨⟨r', s'⟩, ⟨⟨hr', hs'⟩, hmem⟩, heq⟩
    have hh := two_digit_unique hs hs' (hrep.trans heq.symm)
    have hr : r < b := by rwa [hh.1]
    have hdigit : if d = 1 then r + s ≤ b ∧ 0 < s
        else (r + s < b ∧ 0 < s) ∨ (r + s = b ∧ s < d) := by
      rwa [hh.1, hh.2]
    have hz : 0 < s := by
      by_cases hd' : d = 1
      · rw [ite_eq_left hd'] at hdigit
        exact hdigit.2
      · rw [ite_eq_right hd'] at hdigit
        omega
    have hu : 0 < u := by omega
    have hU : u ≤ b ^ 2 := by
      rw [← hrep, Nat.pow_two]
      exact ((Nat.mul_add_lt_iff_of_lt hs hb0).2 (Or.inl hr)).le
    exact ⟨hu, hU, (hcond hu hU hr).mpr hdigit⟩

end MetaMathlibExt
