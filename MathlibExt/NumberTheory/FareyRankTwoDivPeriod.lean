/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Nat.Totient
public import MathlibExt.NumberTheory.Farey
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Interval.Finset.Basic
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Periodicity of the Farey rank at two over odd denominators

For odd `k > 2`, positive even `c`, and positive `p`, let `k' = k + p * lcm(1, …, c)`.
Corollary 8 relates the rank of `2/k` at order `c * k / 2` to the rank of `2/k'` at order
`c * k' / 2`. We group reduced fractions by numerator, then translate the denominator intervals
and count the additional complete coprime blocks. This does not require the paper's formula
for the rank at arbitrary Farey orders.

## References

* Rogelio Tomás García, [Farey Fractions with Equal Numerators and the Rank of Unit
  Fractions](https://math.colgate.edu/~integers/y63/y63.pdf), *INTEGERS* 24 (2024),
  Article A63, pp. 1–9, §1 (rank convention, pp. 1–2) and Corollary 8, second part (pp. 8–9).
-/

namespace MathlibExt.NumberTheory.FareyNumeratorWanted

open Finset

@[expose] public section

/-- The paper's `I_n(x) = |F_n^x|`: the number of
fractions of the Farey sequence `F_n`, with `0/1`
excluded, strictly below `x`. For `x = 1/k` this is
the rank of `1/k` in `F_n`.

Source: Rogelio Tomás García, "Farey Fractions with
Equal Numerators and the Rank of Unit Fractions",
INTEGERS 24 (2024), Article A63, Sections 1 and 2.1. -/
def fareyRank (n : ℕ) (x : ℚ) : ℕ :=
  ((Farey.fareyFinset n).filter (fun q => 0 < q ∧ q < x)).card

/-- **Farey rank by numerator.** For `2 ≤ k` and any natural `c`, the rank of `2/k` at order
`c * k / 2` is the sum, over numerators `1 ≤ j ≤ c`, of the number of denominators coprime to `j`
in the interval `j * k / 2 < b ≤ c * k / 2`, where the quotients in the bounds are natural
number divisions. -/
theorem fareyRank_two_div_eq_sum_card_coprime (c k : ℕ) (hk : 2 ≤ k) :
    fareyRank (c * k / 2) (2 / (k : ℚ)) =
      ∑ j ∈ Icc 1 c, ((Ioc (j * k / 2) (c * k / 2)).filter j.Coprime).card := by
  have hkq : (0 : ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  have hcut : (2 : ℚ) / k ≤ 1 := (div_le_one hkq).2 (by exact_mod_cast hk)
  have below (j b : ℕ) (hb : 0 < b) :
      (j : ℚ) / b < 2 / (k : ℚ) ↔ j * k / 2 < b := by
    have hbq : (0 : ℚ) < b := by exact_mod_cast hb
    rw [div_lt_div_iff₀ hbq hkq, Nat.div_lt_iff_lt_mul (by decide : 0 < 2), mul_comm b 2]
    exact_mod_cast Iff.rfl
  have recover (q : ℚ) (hq : 0 ≤ q) : (q.num.natAbs : ℚ) / q.den = q := by
    rw [Rat.natCast_div_eq_divInt, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq), Rat.num_divInt_den]
  have parts (j b : ℕ) (hb : 0 < b) (hcop : j.Coprime b) :
      ((j : ℚ) / b).num.natAbs = j ∧ ((j : ℚ) / b).den = b := by
    have hbi : 0 < (b : ℤ) := by exact_mod_cast hb
    have hcopi : Nat.Coprime (j : ℤ).natAbs (b : ℤ).natAbs := by simpa using hcop
    exact ⟨by simpa using congrArg Int.natAbs (Rat.num_div_eq_of_coprime hbi hcopi),
      by simpa using congrArg Int.natAbs (Rat.den_div_eq_of_coprime hbi hcopi)⟩
  let D := fun j : ℕ => (Ioc (j * k / 2) (c * k / 2)).filter j.Coprime
  rw [fareyRank, ← card_sigma (σ := fun _ => ℕ) (Icc 1 c) D]
  refine card_nbij' (fun q => ⟨q.num.natAbs, q.den⟩) (fun s => (s.1 : ℚ) / s.2) ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨hqF, hq0, hqx⟩ := mem_filter.mp hq
    have hqd := (Farey.mem_fareyFinset_iff _ _ |>.mp hqF).2.2
    have hj0 : 0 < q.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr hq0).ne'
    have hqx' : (q.num.natAbs : ℚ) / q.den < 2 / (k : ℚ) := by rwa [recover q hq0.le]
    have hb := (below q.num.natAbs q.den q.pos).1 hqx'
    have hjc : q.num.natAbs ≤ c := by
      apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < k)
      have h := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).1 (hb.trans_le hqd)
      exact h.le.trans (Nat.div_mul_le_self _ _)
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hj0, hjc⟩, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hb, hqd⟩,
      q.reduced⟩⟩
  · intro s hs
    obtain ⟨hj, hb⟩ := mem_sigma.mp hs
    obtain ⟨⟨hjb, hbn⟩, hcop⟩ := (mem_filter.mp hb).imp_left mem_Ioc.mp
    have hb0 : 0 < s.2 := Nat.zero_lt_of_lt hjb
    have hx := (below s.1 s.2 hb0).2 hjb
    have hpos : (0 : ℚ) < (s.1 : ℚ) / s.2 := by
      exact div_pos (by exact_mod_cast (mem_Icc.mp hj).1) (by exact_mod_cast hb0)
    have hden := (parts s.1 s.2 hb0 hcop).2
    exact mem_filter.mpr ⟨(Farey.mem_fareyFinset_iff _ _).2 ⟨hpos.le, hx.le.trans hcut,
      hden ▸ hbn⟩, hpos, hx⟩
  · intro q hq
    exact recover q (mem_filter.mp hq).2.1.le
  · rintro ⟨j, b⟩ hs
    obtain ⟨hb, hcop⟩ := mem_filter.mp (mem_sigma.mp hs).2
    obtain ⟨hn, hd⟩ := parts j b (Nat.zero_lt_of_lt (mem_Ioc.mp hb).1) hcop
    simp only [hn, hd]

end

/- A translation by a multiple of `j` preserves coprimality to `j`. -/
private theorem card_coprime_Ioc_translate (j a b u : ℕ) :
    ((Ioc (a + j * u) (b + j * u)).filter j.Coprime).card =
      ((Ioc a b).filter j.Coprime).card := by
  rw [← Finset.map_add_right_Ioc, Finset.filter_map, Finset.card_map]
  simp [Nat.coprime_add_mul_left_right]

/- Each complete block of length `j` contributes exactly `j.totient` terms. -/
private theorem card_coprime_Ioc_blocks (j b m : ℕ) :
    ((Ioc b (b + j * m)).filter j.Coprime).card = m * j.totient := by
  induction m with
  | zero => simp
  | succ m ih =>
    let a := b + j * m
    have hba : b ≤ a := Nat.le_add_right ..
    have hab : a ≤ a + j := Nat.le_add_right ..
    have hblock : ((Ioc a (a + j)).filter j.Coprime).card = j.totient := by
      rw [← Ico_add_one_add_one_eq_Ioc, show a + j + 1 = a + 1 + j by omega,
        Nat.filter_coprime_Ico_eq_totient]
    rw [Nat.mul_succ, ← add_assoc, ← Ioc_union_Ioc_eq_Ioc hba hab, filter_union,
      card_union_of_disjoint ((Ioc_disjoint_Ioc_of_le (le_refl a)).mono
        (filter_subset _ _) (filter_subset _ _)), ih, hblock, Nat.succ_mul]

/- Translate the old denominator interval with its lower endpoint, then count the extra blocks. -/
private theorem card_denoms_add_twice (c k u j : ℕ) (hj : 0 < j) (hjc : j ≤ c)
    (hdiv : j ∣ c * u) :
    (((Ioc (j * (k + 2 * u) / 2) (c * (k + 2 * u) / 2)).filter j.Coprime).card : ℚ) =
      ((Ioc (j * k / 2) (c * k / 2)).filter j.Coprime).card +
        (u : ℚ) * ((c : ℚ) * (j.totient : ℚ) / j - j.totient) := by
  have shift (i : ℕ) : i * (k + 2 * u) / 2 = i * k / 2 + i * u := by
    have h : i * (k + 2 * u) = i * k + 2 * (i * u) := by ring
    omega
  have hab := Nat.div_le_div_right (Nat.mul_le_mul_right k hjc) (c := 2)
  have hle := Nat.mul_le_mul_right u hjc
  obtain ⟨m, hm⟩ := Nat.dvd_sub hdiv (dvd_mul_right j u)
  have hsum : j * u + j * m = c * u := by omega
  let b := c * k / 2 + j * u
  have hnew : c * k / 2 + c * u = b + j * m := by dsimp [b]; omega
  have hfirst : j * k / 2 + j * u ≤ b := Nat.add_le_add_right hab _
  have hlast : b ≤ b + j * m := Nat.le_add_right ..
  rw [shift, shift, hnew, ← Ioc_union_Ioc_eq_Ioc hfirst hlast, filter_union,
    card_union_of_disjoint ((Ioc_disjoint_Ioc_of_le (le_refl b)).mono
      (filter_subset _ _) (filter_subset _ _)), Nat.cast_add,
    show b = c * k / 2 + j * u by rfl, card_coprime_Ioc_translate, card_coprime_Ioc_blocks,
    Nat.cast_mul]
  have hq : (j : ℚ) * u + j * m = c * u := by exact_mod_cast hsum
  have hjq : (j : ℚ) ≠ 0 := by exact_mod_cast hj.ne'
  field_simp
  linear_combination (j.totient : ℚ) * hq

/-- **Corollary 8**, second part: for odd `k > 2`,
positive even `c` and positive `p`, with
`L = lcm(1, …, c)`, `k' = k + p L`, `n = ck/2` and
`n' = ck'/2`,
`I_{n'}(2/k') = I_n(2/k) + ((k' - k)/2) A(c)`, where
`A(c) = c ∑_{j ≤ c} φ(j)/j - Φ(c)` (`k' - k` written
`p * L`).

Source: Rogelio Tomás García, "Farey Fractions with
Equal Numerators and the Rank of Unit Fractions",
INTEGERS 24 (2024), Article A63, Corollary 8. -/
public theorem fareyRank_two_div_add_lcm (c k p : ℕ)
    (hk : Odd k) (hk2 : 2 < k) (hc : Even c) (hc0 : 0 < c)
    (hp : 0 < p) :
    let L := (Finset.Icc 1 c).lcm id
    (fareyRank (c * (k + p * L) / 2) (2 / ((k + p * L : ℕ) : ℚ)) : ℚ) =
      fareyRank (c * k / 2) (2 / (k : ℚ)) +
        ((p * L : ℕ) : ℚ) / 2 *
          ((c : ℚ) * ∑ j ∈ Finset.Icc 1 c, (Nat.totient j : ℚ) / j -
            ∑ j ∈ Finset.Icc 1 c, (Nat.totient j : ℚ)) := by
  -- Keep the hypotheses of Corollary 8; the interval argument needs neither oddness nor `0 < p`.
  have _ := hk
  have _ := hp
  intro L
  have hL {j : ℕ} (hj : j ∈ Icc 1 c) : j ∣ L := dvd_lcm (f := id) hj
  obtain ⟨d, hd⟩ := even_iff_two_dvd.mp hc
  obtain ⟨u, hu⟩ : 2 ∣ p * L :=
    (hL (j := 2) (mem_Icc.mpr ⟨by decide, by omega⟩)).trans (dvd_mul_left L p)
  have hcu : c * u = p * L * d := by rw [hd, hu]; ring
  rw [hu, fareyRank_two_div_eq_sum_card_coprime c _ (by omega),
    fareyRank_two_div_eq_sum_card_coprime c k hk2.le]
  push_cast
  have huq : (2 : ℚ) * u / 2 = u := by ring
  simp only [huq, mul_sub, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [card_denoms_add_twice c k u j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
    (hcu ▸ ((hL hj).trans (dvd_mul_left L p)).trans (dvd_mul_right (p * L) d))]
  ring

end MathlibExt.NumberTheory.FareyNumeratorWanted
