/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.Find
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Small additive bases for sparse sets of integers

A power modulus has a small set of residues containing a common translate of every
sufficiently small set. We split each quotient fiber into chunks, lift their translates
using at most two shifts per chunk, and choose the radix so that the residue set
and the number of possible quotient fibers are both small compared with `√n`.

The mathematical resolution is due to N. Alon, B. Bukh, and B. Sudakov,
[*Discrete Kakeya-type problems and small bases*](https://web.math.princeton.edu/~nalon/PDFS/dkakeya2.pdf),
Israel J. Math. 174 (2009), 285–301, Corollary 1.5(a) and the transfer in §1. The
finite residue construction specializes the digit correction in the proof of Theorem 2.1;
the proof here establishes the uniform little-o conclusion, not the paper's logarithmic rate.

## Statement provenance

See [T. F. Bloom, *Erdős Problems*, Problem 806](https://www.erdosproblems.com/806).
The problem is recorded in UnsolvedMath as UM-30007043 (`EP-806`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0. The threshold for `n` is uniform over the finite sets
`A ⊆ [1, n]`, and `B + B` is the pointwise sumset of a finite set of integers.
For comparison, see Formal Conjectures' `ErdosProblems/806.lean`; no code from that
statement is imported.

An [earlier Lean proof](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos806.lean#L744)
credits Codex and GPT-5.6 Sol and uses a closely related power-modulus argument for
natural-number input sets. This file does not import that development.
-/

open Pointwise
open scoped BigOperators

namespace MathlibExt.NumberTheory.SmallSumsetBasisErdosProblem806Wanted

-- The `i`-th digit is zero: all lower and higher digits range independently.
private def zeroDigitSlice (q k i : ℕ) : Finset ℕ :=
  ((Finset.range (q ^ i)).product (Finset.range (q ^ (k - (i + 1))))).image
    (fun p ↦ p.1 + q ^ (i + 1) * p.2)

private def zeroDigitUnion (q k : ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | j + 1 => zeroDigitUnion q k j ∪ zeroDigitSlice q k j

private theorem add_digit_lt {a b r n : ℕ} (ha : a < r) (hb : b < n) :
    a + r * b < r * n :=
  calc
    a + r * b < r + r * b := Nat.add_lt_add_right ha _
    _ = r * (b + 1) := by rw [Nat.mul_succ, Nat.add_comm]
    _ ≤ r * n := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hb)

private theorem split_power {q k i : ℕ} (hi : i < k) :
    q ^ (k - (i + 1)) * q ^ (i + 1) = q ^ k := by
  rw [← Nat.pow_add, show k - (i + 1) + (i + 1) = k by omega]

private theorem zeroDigitSlice_subset {q k i : ℕ} (hq : 0 < q) (hi : i < k) :
    zeroDigitSlice q k i ⊆ Finset.range (q ^ k) := by
  intro x hx
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
  have hlow : q ^ i ≤ q ^ (i + 1) := Nat.pow_le_pow_right hq (Nat.le_succ i)
  apply Finset.mem_range.mpr
  rw [← split_power hi, Nat.mul_comm (q ^ (k - (i + 1)))]
  exact add_digit_lt (lt_of_lt_of_le (Finset.mem_range.mp ha) hlow) (Finset.mem_range.mp hb)

private theorem card_zeroDigitSlice_le {q k i : ℕ} (hi : i < k) :
    (zeroDigitSlice q k i).card ≤ q ^ (k - 1) := by
  unfold zeroDigitSlice
  refine Finset.card_image_le.trans ?_
  rw [Finset.product_eq_sprod, Finset.card_product, Finset.card_range, Finset.card_range,
    ← Nat.pow_add, show i + (k - (i + 1)) = k - 1 by omega]

private theorem mem_zeroDigitSlice {q k i x : ℕ} (hq : 0 < q) (hi : i < k)
    (hx : x < q ^ k) (hzero : x % q ^ (i + 1) < q ^ i) : x ∈ zeroDigitSlice q k i := by
  have hhigh : x / q ^ (i + 1) < q ^ (k - (i + 1)) :=
    (Nat.div_lt_iff_lt_mul (Nat.pow_pos hq)).2 (by rwa [split_power hi])
  exact Finset.mem_image.mpr ⟨(x % q ^ (i + 1), x / q ^ (i + 1)),
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr hzero, Finset.mem_range.mpr hhigh⟩,
    Nat.mod_add_div _ _⟩

private theorem zeroDigitUnion_spec {q k : ℕ} (hq : 0 < q) (j : ℕ) (hj : j ≤ k) :
    zeroDigitUnion q k j ⊆ Finset.range (q ^ k) ∧
      (zeroDigitUnion q k j).card ≤ j * q ^ (k - 1) ∧
      ∀ i < j, zeroDigitSlice q k i ⊆ zeroDigitUnion q k j := by
  induction j with
  | zero => simp [zeroDigitUnion]
  | succ j ih =>
      obtain ⟨hsub, hcard, hmem⟩ := ih (by omega)
      have hjk : j < k := by omega
      rw [zeroDigitUnion]
      refine ⟨Finset.union_subset hsub (zeroDigitSlice_subset hq hjk), ?_, ?_⟩
      · rw [Nat.succ_mul]
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add hcard (card_zeroDigitSlice_le hjk))
      · intro i hi x hx
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
        · exact Finset.mem_union_left _ (hmem i h hx)
        · exact Finset.mem_union_right _ hx

-- At the insert step, a multiple of `q ^ s.card` changes the new digit without
-- changing any of the congruences that certify zero digits for the old elements.
private theorem exists_zero_digit_shift {q : ℕ} (hq : 0 < q) (s : Finset ℕ) :
    ∃ g < q ^ s.card, ∀ t ∈ s, ∃ i < s.card, (t + g) % q ^ (i + 1) < q ^ i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert a s ha ih =>
      obtain ⟨g, hg, hs⟩ := ih
      rw [Finset.card_insert_of_notMem ha]
      let m := q ^ s.card
      let e := ((a + g) / m) % q
      let d := if e = 0 then 0 else q - e
      have hm : 0 < m := Nat.pow_pos hq
      have heq : e < q := Nat.mod_lt _ hq
      have hd : d < q := by
        dsimp only [d]
        split <;> omega
      have hcancel : (e + d) % q = 0 := by
        by_cases he : e = 0
        · simp [d, he]
        · rw [show d = q - e by simp [d, he], Nat.add_sub_of_le heq.le, Nat.mod_self]
      refine ⟨g + m * d, ?_, ?_⟩
      · rw [Nat.pow_succ]
        exact add_digit_lt hg hd
      · intro t ht
        rcases Finset.mem_insert.mp ht with hta | ht
        · subst t
          refine ⟨s.card, Nat.lt_succ_self _, ?_⟩
          change (a + (g + m * d)) % q ^ (s.card + 1) < m
          rw [Nat.pow_succ]
          apply (Nat.div_eq_zero_iff_lt hm).1
          rw [Nat.mod_mul_right_div_self, ← Nat.add_assoc, Nat.add_mul_div_left _ _ hm]
          simpa only [e, Nat.mod_add_mod] using hcancel
        · obtain ⟨i, hi, hzero⟩ := hs t ht
          have hdiv : q ^ (i + 1) ∣ m * d :=
            Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow q (by omega)) d
          refine ⟨i, by omega, ?_⟩
          rw [← Nat.add_assoc, Nat.add_mod (t + g) (m * d), Nat.mod_eq_zero_of_dvd hdiv,
            Nat.add_zero, Nat.mod_mod]
          exact hzero

/-- Below `q ^ k` there is a set of at most `k * q ^ (k - 1)` residues containing a
common translate modulo `q ^ k` of every set of at most `k` natural numbers. -/
private theorem exists_common_residue_set (q k : ℕ) (hq : 1 < q) :
    ∃ U : Finset ℕ, U ⊆ Finset.range (q ^ k) ∧ U.card ≤ k * q ^ (k - 1) ∧
      ∀ T : Finset ℕ, T.card ≤ k → ∃ g < q ^ k, ∀ t ∈ T, (t + g) % (q ^ k) ∈ U := by
  have hq0 : 0 < q := by omega
  obtain ⟨hsub, hcard, hmem⟩ := zeroDigitUnion_spec hq0 k le_rfl
  refine ⟨zeroDigitUnion q k k, hsub, hcard, ?_⟩
  intro T hT
  obtain ⟨g, hg, hs⟩ := exists_zero_digit_shift hq0 T
  refine ⟨g, lt_of_lt_of_le hg (Nat.pow_le_pow_right (by omega) hT), ?_⟩
  intro t ht
  obtain ⟨i, hi, hzero⟩ := hs t ht
  have hik : i < k := lt_of_lt_of_le hi hT
  apply hmem i hik
  refine mem_zeroDigitSlice hq0 hik (Nat.mod_lt _ (Nat.pow_pos hq0)) ?_
  rwa [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow q (Nat.succ_le_of_lt hik))]

private def carryShifts (m b g : ℕ) : Finset ℤ :=
  {(b : ℤ) * m - g, ((b : ℤ) + 1) * m - g}

private theorem carryShifts_card (m b g : ℕ) : (carryShifts m b g).card ≤ 2 := by
  unfold carryShifts
  exact (Finset.card_insert_le _ _).trans (by simp)

-- Lifting a translate from the residue ring uses at most two integer shifts,
-- since the sum of the remainder and the shift is less than twice the modulus.
private theorem lift_chunk {m b k : ℕ} (hm : 0 < m) (U S : Finset ℕ)
    (hU : ∀ T : Finset ℕ, T.card ≤ k →
      ∃ g < m, ∀ t ∈ T, (t + g) % m ∈ U)
    (hS : S.card ≤ k) (hb : ∀ t ∈ S, t / m = b) :
    ∃ D : Finset ℤ, D.card ≤ 2 ∧
      ∀ t ∈ S, (t : ℤ) ∈ U.map (Nat.castEmbedding : ℕ ↪ ℤ) + D := by
  obtain ⟨g, hg, hgS⟩ := hU S hS
  refine ⟨carryShifts m b g, carryShifts_card _ _ _, ?_⟩
  intro t ht
  let r := t % m + g
  let u := r % m
  let c := r / m
  have hc : c < 2 := (Nat.div_lt_iff_lt_mul hm).2 (by
    have hr := Nat.mod_lt t hm
    change t % m + g < 2 * m
    omega)
  have hu : u = (t + g) % m := by
    rw [Nat.add_mod t g m, Nat.mod_eq_of_lt hg]
  have hUmem : (u : ℤ) ∈ U.map (Nat.castEmbedding : ℕ ↪ ℤ) :=
    Finset.mem_map.mpr ⟨u, hu ▸ hgS t ht, rfl⟩
  have ht' : t % m + m * b = t := by simpa only [hb t ht] using Nat.mod_add_div t m
  have hr' : u + m * c = t % m + g := Nat.mod_add_div r m
  have htZ : ((t % m : ℕ) : ℤ) + (m : ℤ) * (b : ℤ) = t := by exact_mod_cast ht'
  have hrZ : (u : ℤ) + (m : ℤ) * (c : ℤ) = ((t % m : ℕ) : ℤ) + g := by
    exact_mod_cast hr'
  let v := ((b : ℤ) + c) * m - g
  have hv : v ∈ carryShifts m b g := by
    have hc' : c = 0 ∨ c = 1 := by
      rcases Nat.eq_zero_or_pos c with h | h
      · exact Or.inl h
      · exact Or.inr (Nat.le_antisymm (Nat.le_of_lt_succ hc) h)
    rcases hc' with h | h <;> simp [v, carryShifts, h]
  exact Finset.mem_add.mpr ⟨(u : ℤ), hUmem, v, hv, by dsimp only [v]; nlinarith [htZ, hrZ]⟩

-- Remove k points at a time within one quotient fiber. Each chunk contributes
-- at most two integer shifts, including at most two for the final short chunk.
private theorem cover_fiber {m b k : ℕ} (hm : 0 < m) (hk : 0 < k) (U S : Finset ℕ)
    (hU : ∀ T : Finset ℕ, T.card ≤ k →
      ∃ g < m, ∀ t ∈ T, (t + g) % m ∈ U)
    (hb : ∀ t ∈ S, t / m = b) :
    ∃ D : Finset ℤ, D.card ≤ 2 * (S.card / k + 1) ∧
      ∀ t ∈ S, (t : ℤ) ∈ U.map (Nat.castEmbedding : ℕ ↪ ℤ) + D := by
  classical
  induction hs : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases hsmall : S.card ≤ k
    · obtain ⟨D, hD, hc⟩ := lift_chunk hm U S hU hsmall hb
      have hbound : 2 ≤ 2 * (n / k + 1) := by
        simpa only [Nat.mul_one] using
          Nat.mul_le_mul_left 2 (Nat.succ_le_succ (Nat.zero_le (n / k)))
      exact ⟨D, hD.trans hbound, hc⟩
    have hkS : k ≤ S.card := by omega
    obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq hkS
    obtain ⟨D₁, hD₁, hc₁⟩ := lift_chunk hm U T hU hT.le (fun t ht ↦ hb t (hTS ht))
    let R := S \ T
    have hR : R.card = S.card - k := by
      change (S \ T).card = S.card - k
      rw [Finset.card_sdiff_of_subset hTS, hT]
    obtain ⟨D₂, hD₂, hc₂⟩ := ih R.card (by omega) R
      (fun t ht ↦ hb t (Finset.sdiff_subset ht)) rfl
    refine ⟨D₁ ∪ D₂, (Finset.card_union_le _ _).trans ?_, ?_⟩
    · rw [hR, ← Nat.div_eq_sub_div hk hkS] at hD₂
      rw [← hs]
      omega
    · intro t ht
      by_cases hTt : t ∈ T
      · obtain ⟨u, hu, v, hv, h⟩ := Finset.mem_add.mp (hc₁ t hTt)
        exact Finset.mem_add.mpr ⟨u, hu, v, Finset.mem_union_left _ hv, h⟩
      · have hRt : t ∈ R := Finset.mem_sdiff.mpr ⟨ht, hTt⟩
        obtain ⟨u, hu, v, hv, h⟩ := Finset.mem_add.mp (hc₂ t hRt)
        exact Finset.mem_add.mpr ⟨u, hu, v, Finset.mem_union_right _ hv, h⟩

private theorem sum_nat_div_le {ι : Type*} (I : Finset ι) (f : ι → ℕ) (k : ℕ) :
    ∑ i ∈ I, f i / k ≤ (∑ i ∈ I, f i) / k := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    simpa only [Finset.sum_insert hi] using
      (Nat.add_le_add_left ih (f i / k)).trans Nat.div_add_div_le_add_div

private theorem cover_bounded_naturals {m k n : ℕ} (hm : 0 < m) (hk : 0 < k)
    (U A : Finset ℕ) (hU : ∀ T : Finset ℕ, T.card ≤ k →
      ∃ g < m, ∀ t ∈ T, (t + g) % m ∈ U)
    (hA : ∀ a ∈ A, a ≤ n) :
    ∃ B : Finset ℤ, B.card ≤ U.card + 2 * (A.card / k + (n / m + 1)) ∧
      ∀ a ∈ A, (a : ℤ) ∈ B + B := by
  classical
  let I := Finset.range (n / m + 1)
  let F := fun b ↦ A.filter (fun a ↦ a / m = b)
  let Uℤ := U.map (Nat.castEmbedding : ℕ ↪ ℤ)
  have hF (b : ℕ) : ∃ D : Finset ℤ, D.card ≤ 2 * ((F b).card / k + 1) ∧
      ∀ a ∈ F b, (a : ℤ) ∈ Uℤ + D :=
    cover_fiber hm hk U (F b) hU (fun _ ha ↦ (Finset.mem_filter.mp ha).2)
  choose D hD hcover using hF
  have hI (a : ℕ) (ha : a ∈ A) : a / m ∈ I :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hA a ha)))
  have hcard : A.card = ∑ b ∈ I, (F b).card :=
    Finset.card_eq_sum_card_fiberwise (fun x hx ↦ hI x hx)
  let B := Uℤ ∪ I.biUnion D
  refine ⟨B, ?_, ?_⟩
  · have hcount : (I.biUnion D).card ≤ 2 * (A.card / k + (n / m + 1)) := calc
      (I.biUnion D).card ≤ ∑ b ∈ I, (D b).card := Finset.card_biUnion_le
      _ ≤ ∑ b ∈ I, 2 * ((F b).card / k + 1) :=
        Finset.sum_le_sum (fun b _ ↦ hD b)
      _ = 2 * ((∑ b ∈ I, (F b).card / k) + (n / m + 1)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        simp [I]
      _ ≤ 2 * (A.card / k + (n / m + 1)) := by
        rw [hcard]
        exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (sum_nat_div_le I _ _) _)
    exact (Finset.card_union_le _ _).trans (by rw [Finset.card_map]; omega)
  · intro a ha
    have hFmem : a ∈ F (a / m) := Finset.mem_filter.mpr ⟨ha, rfl⟩
    obtain ⟨u, hu, v, hv, h⟩ := Finset.mem_add.mp (hcover (a / m) a hFmem)
    exact Finset.mem_add.mpr ⟨u, Finset.mem_union_left _ hu, v,
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a / m, hI a ha, hv⟩), h⟩

private theorem exists_radix {j Q n : ℕ} (hQ : 1 < Q) (hn : Q ^ (2 * j + 1) ≤ n) :
    ∃ q ≥ Q, q ^ (2 * j + 1) ≤ n ∧ n < (q + 1) ^ (2 * j + 1) := by
  let d := 2 * j + 1
  have hex : ∃ q : ℕ, n < (q + 1) ^ d :=
    ⟨n, (Nat.lt_succ_self n).trans_le (by
      simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos n) (show 1 ≤ d by omega))⟩
  let q := Nat.find hex
  have hup : n < (q + 1) ^ d := Nat.find_spec hex
  have hq : Q ≤ q := by
    by_contra! h
    exact (not_lt_of_ge ((Nat.pow_le_pow_left (by omega : q + 1 ≤ Q) d).trans hn)) hup
  have hm : q - 1 < Nat.find hex := by change q - 1 < q; omega
  have hlo : q ^ d ≤ n := by
    have h := Nat.find_min hex hm
    simpa only [show q - 1 + 1 = q by omega, not_lt] using h
  exact ⟨q, hq, hlo, hup⟩

private theorem sqrt_odd_power {x : ℝ} (hx : 0 ≤ x) (j : ℕ) :
    Real.sqrt (x ^ (2 * j + 1)) = x ^ j * Real.sqrt x := by
  rw [show 2 * j + 1 = j * 2 + 1 by omega, pow_succ, pow_mul,
    Real.sqrt_mul (sq_nonneg (x ^ j)), Real.sqrt_sq (pow_nonneg hx _)]

private theorem exists_balanced_radix {ε : ℝ} (hε : 0 < ε) (j : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ q : ℕ, 1 < q ∧
      ((j + 1 : ℕ) : ℝ) * (q : ℝ) ^ j ≤ ε / 4 * Real.sqrt n ∧
      2 * (n : ℝ) / (q : ℝ) ^ (j + 1) ≤ ε / 4 * Real.sqrt n ∧
      2 ≤ ε / 4 * Real.sqrt n := by
  let c : ℝ := (j + 1 : ℕ)
  let d : ℝ := (2 : ℝ) ^ (j + 1)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have ha : 0 ≤ 4 * c / ε := by positivity
  have hb : 0 ≤ 8 * d / ε := by positivity
  have h₀ : 0 ≤ (8 : ℝ) / ε := by positivity
  obtain ⟨R, hR⟩ := exists_nat_ge (4 * c / ε + 8 * d / ε + 8 / ε)
  let Q := max 2 (R ^ 2)
  have hQ : 1 < Q := lt_of_lt_of_le (by decide : 1 < 2) (le_max_left _ _)
  refine (Filter.eventually_ge_atTop (Q ^ (2 * j + 1))).mono ?_
  intro n hn
  obtain ⟨q, hq, hlo, hup⟩ := exists_radix hQ hn
  have hq1 : 1 < q := hQ.trans_le hq
  have hqR : (R : ℝ) ≤ Real.sqrt q := by
    have hcast : (R : ℝ) ^ 2 ≤ (q : ℝ) := by
      exact_mod_cast (le_max_right 2 (R ^ 2)).trans hq
    simpa only [Real.sqrt_sq (Nat.cast_nonneg R)] using Real.sqrt_le_sqrt hcast
  have hqPos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hqOne : (1 : ℝ) ≤ q := by exact_mod_cast hq1.le
  have hx : 0 ≤ (q : ℝ) ^ j := pow_nonneg hqPos.le _
  have hs : 0 ≤ Real.sqrt q := Real.sqrt_nonneg _
  have hns : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hsquare : Real.sqrt q ^ 2 = (q : ℝ) := Real.sq_sqrt hqPos.le
  have hloR : (q : ℝ) ^ j * Real.sqrt q ≤ Real.sqrt n := by
    rw [← sqrt_odd_power hqPos.le]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hlo)
  have hq_le_n : Real.sqrt q ≤ Real.sqrt n :=
    (le_mul_of_one_le_left hs (one_le_pow₀ hqOne)).trans hloR
  have hupR : Real.sqrt n ≤ d * ((q : ℝ) ^ j * Real.sqrt q) := by
    have hx' : (n : ℝ) ≤ (2 * (q : ℝ)) ^ (2 * j + 1) := by
      have h₁ : (n : ℝ) ≤ ((q : ℝ) + 1) ^ (2 * j + 1) := by exact_mod_cast hup.le
      exact h₁.trans (pow_le_pow_left₀ (by positivity) (by linarith : (q : ℝ) + 1 ≤ 2 * q) _)
    have ht : Real.sqrt (2 * (q : ℝ)) ≤ 2 * Real.sqrt q := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_right (by simp) hs
    calc
      Real.sqrt n ≤ Real.sqrt ((2 * (q : ℝ)) ^ (2 * j + 1)) := Real.sqrt_le_sqrt hx'
      _ = (2 * (q : ℝ)) ^ j * Real.sqrt (2 * (q : ℝ)) := sqrt_odd_power (by positivity) _
      _ ≤ (2 * (q : ℝ)) ^ j * (2 * Real.sqrt q) := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = d * ((q : ℝ) ^ j * Real.sqrt q) := by dsimp [d]; rw [mul_pow, pow_succ]; ring
  have ha' : c ≤ ε / 4 * Real.sqrt q := by
    have hx' : 4 * c / ε ≤ Real.sqrt q := by linarith only [hR,hqR,hb,h₀]
    have hh := (div_le_iff₀ hε).mp hx'
    nlinarith only [hh]
  have hb' : d ≤ ε / 8 * Real.sqrt q := by
    have hx' : 8 * d / ε ≤ Real.sqrt q := by linarith only [hR,hqR,ha,h₀]
    have hh := (div_le_iff₀ hε).mp hx'
    nlinarith only [hh]
  have h₀' : 2 ≤ ε / 4 * Real.sqrt n := by
    have hx' : (8 : ℝ) / ε ≤ Real.sqrt n := by linarith only [hR,hqR,hq_le_n,ha,hb]
    have hh := (div_le_iff₀ hε).mp hx'
    nlinarith only [hh]
  refine ⟨q, hq1, ?_, ?_, h₀'⟩
  · change c * (q : ℝ) ^ j ≤ ε / 4 * Real.sqrt n
    calc
      _ ≤ (ε / 4 * Real.sqrt q) * (q : ℝ) ^ j := mul_le_mul_of_nonneg_right ha' hx
      _ = ε / 4 * ((q : ℝ) ^ j * Real.sqrt q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hloR (by positivity)
  have hclose : Real.sqrt n ≤ ε / 8 * (q : ℝ) ^ (j + 1) := calc
    _ ≤ d * ((q : ℝ) ^ j * Real.sqrt q) := hupR
    _ ≤ (ε / 8 * Real.sqrt q) * ((q : ℝ) ^ j * Real.sqrt q) :=
      mul_le_mul_of_nonneg_right hb' (mul_nonneg hx hs)
    _ = ε / 8 * ((q : ℝ) ^ j * Real.sqrt q ^ 2) := by ring
    _ = ε / 8 * (q : ℝ) ^ (j + 1) := by rw [hsquare, pow_succ]
  apply (div_le_iff₀ (pow_pos hqPos _)).2
  have hh := mul_le_mul_of_nonneg_right hclose hns
  nlinarith only [hh, Real.sq_sqrt (Nat.cast_nonneg n)]

private theorem exists_small_basis {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (n : ℤ) →
      (A.card : ℝ) ≤ Real.sqrt n → ∃ B : Finset ℤ, A ⊆ B + B ∧
        (B.card : ℝ) ≤ ε * Real.sqrt n := by
  obtain ⟨j, hj⟩ := exists_nat_ge ((8 : ℝ) / ε)
  let k := j + 1
  have hk : 0 < k := Nat.succ_pos _
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have heK : 2 / (k : ℝ) ≤ ε / 4 := by
    have h := (div_le_iff₀ hε).mp hj
    apply (div_le_iff₀ hkR).2
    simp only [k, Nat.cast_add, Nat.cast_one]
    nlinarith only [h, hε]
  refine (exists_balanced_radix hε j).mono ?_
  intro n hn A hA hsize
  obtain ⟨q, hq, hUnum, hblocks, hconst⟩ := hn
  let m := q ^ k
  have hm : 0 < m := pow_pos (by omega) _
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  obtain ⟨U, _, hUcard, hcoverU⟩ := exists_common_residue_set q k hq
  let S := A.image Int.toNat
  have ha0 (a : ℤ) (ha : a ∈ A) : 0 ≤ a :=
    (by decide : (0 : ℤ) ≤ 1).trans (Finset.mem_Icc.mp (hA ha)).1
  have hS (t : ℕ) (ht : t ∈ S) : t ≤ n := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
    have h : (a.toNat : ℤ) ≤ (n : ℤ) := by
      rw [Int.toNat_of_nonneg (ha0 a ha)]
      exact (Finset.mem_Icc.mp (hA ha)).2
    exact_mod_cast h
  have hsizeS : (S.card : ℝ) ≤ Real.sqrt n :=
    (show (S.card : ℝ) ≤ A.card by exact_mod_cast Finset.card_image_le).trans hsize
  obtain ⟨B, hB, hcover⟩ := cover_bounded_naturals hm hk U S hcoverU hS
  refine ⟨B, ?_, ?_⟩
  · intro a ha
    have h := hcover a.toNat (Finset.mem_image_of_mem Int.toNat ha)
    simpa only [Int.toNat_of_nonneg (ha0 a ha)] using h
  have hUp : (U.card : ℝ) ≤ ε / 4 * Real.sqrt n := by
    have h : (U.card : ℝ) ≤ (k : ℝ) * (q : ℝ) ^ (k - 1) := by exact_mod_cast hUcard
    refine h.trans ?_
    simpa only [k, Nat.add_sub_cancel] using hUnum
  have hSp : 2 * ((S.card / k : ℕ) : ℝ) ≤ ε / 4 * Real.sqrt n := calc
    _ ≤ 2 * ((S.card : ℝ) / (k : ℝ)) := mul_le_mul_of_nonneg_left Nat.cast_div_le (by norm_num)
    _ ≤ 2 * (Real.sqrt n / (k : ℝ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsizeS hkR.le) (by norm_num)
    _ = (2 / (k : ℝ)) * Real.sqrt n := by ring
    _ ≤ ε / 4 * Real.sqrt n := mul_le_mul_of_nonneg_right heK (Real.sqrt_nonneg _)
  have hBp : 2 * ((n / m : ℕ) : ℝ) ≤ ε / 4 * Real.sqrt n := calc
    _ ≤ 2 * ((n : ℝ) / (m : ℝ)) := mul_le_mul_of_nonneg_left Nat.cast_div_le (by norm_num)
    _ = 2 * (n : ℝ) / (q : ℝ) ^ (j + 1) := by
      simp only [m, k, Nat.cast_pow]; ring
    _ ≤ _ := hblocks
  have hcast := (Nat.cast_le (α := ℝ)).2 hB
  push_cast at hcast
  linarith only [hcast, hUp, hSp, hBp, hconst]

@[expose] public section

open Pointwise in
/-- Erdős Problem 806 (Erdős and Newman): for every `ε > 0` and all large `n`, every
`A ⊆ {1, …, n}` with `|A| ≤ √n` lies in `B + B` for some `B ⊆ ℤ` with `|B| ≤ ε √n`. -/
def smallBasisCoversSqrtSets : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (n : ℤ) →
    (A.card : ℝ) ≤ Real.sqrt n → ∃ B : Finset ℤ, A ⊆ B + B ∧ (B.card : ℝ) ≤ ε * Real.sqrt n

/--
The uniform little-o solution to Erdős Problem 806: the threshold for `n` is uniform over
all allowed sets `A`, and `B` is a finite set of integers.

Alon, Bukh, and Sudakov proved the stronger bound
`|B| ≪ (log log n / log n) √n` in
[*Discrete Kakeya-type problems and small bases*](https://web.math.princeton.edu/~nalon/PDFS/dkakeya2.pdf),
Israel J. Math. 174 (2009), 285–301, Corollary 1.5(a) and the transfer from `ℤ/nℤ` in §1.
This declaration proves the uniform little-o statement, not that quantitative rate.
See also [T. F. Bloom, *Erdős Problems*, Problem 806](https://www.erdosproblems.com/806).
-/
public theorem smallBasisCoversSqrtSets_holds : smallBasisCoversSqrtSets :=
  fun _ hε ↦ exists_small_basis hε

end

end MathlibExt.NumberTheory.SmallSumsetBasisErdosProblem806Wanted
