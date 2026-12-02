/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.HigherANumbersTowerTauAdjacentDigits

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A digit criterion for the higher `a`-number rounding indicator

For a prime `p`, a natural number `d` dividing `p - 1`, and `τ = (p + 1)/d`, suppose the
natural number `i` is not divisible by `p`. The rounding indicator `δ(i)` is `1` exactly when
the first fractional base-`p` digit of `τ i` exceeds its units digit. Those digits differ by
Lemma 3, so the first index decides the lexicographic comparison in the definition of `δ`.
The same argument covers `p = 2`, when `d = 1`.

For Proposition 1, the floors after reflection about the two interval midpoints control the two
digits. Both digits are complemented on the long interval. On the short interval the units
digits sum to `p`, while the first fractional digits sum to `p - 1`; Lemma 3 excludes a tie.

## References

* Jeremy Booher, Jack Hsieh, Rakesh Rivera, Vincent Tran, James Upton, and Carol Wu,
  *Higher a-Numbers in `ℤ_p`-Towers via Counting Lattice Points*, INTEGERS 26 (2026),
  Article A78, pp. 1–28, Equation (1), Definition 7, Lemmas 3 and 4, and Example 5 (Table 2).
  Proposition 1 (pp. 12–13) uses the complement argument from the paper.
  The proof uses Lemma 3 as `basePDigit_towerTau_neg_one_eq_zero_iff` from
  `MathlibExt.NumberTheory.HigherANumbersTowerTauAdjacentDigits`.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Lexicographic order on integer sequences.** For sequences
$a, b \colon \mathbb{N} \to \mathbb{Z}$, $a$ is lexicographically larger than $b$ when there is
an index $m$ with $a_j = b_j$ for all $j < m$ and $a_m > b_m$. This is the order used in
Definition 1.

Source: Booher, Hsieh, Rivera, Tran, Upton, and Wu, *Higher a-Numbers in `ℤ_p`-Towers via
Counting Lattice Points*, INTEGERS 26 (2026), Article A78, Equation (1). -/
def SeqLexGt (a b : ℕ → ℤ) : Prop := ∃ m, (∀ j < m, a j = b j) ∧ b m < a m

/-- **The rounding indicator $\delta$.** Let $p$, $d$ and $i$ be natural numbers and let
$\tau = (p + 1)/d$. For a rational $x$ and an integer $k$, write $[p^k](x)$ for the residue of
$\lfloor x / p^k \rfloor$ modulo $p$, the $k$-th base-$p$ digit of $x$. Then $\delta(i) = 0$ if
the integer-part digits $([p^n](\tau i))_{n \ge 0}$ are lexicographically larger than the
fractional digits $([p^{-1-n}](\tau i))_{n \ge 0}$, that is, the two sequences agree at every
index below some $m$ and the first is larger at $m$; otherwise $\delta(i) = 1$.

Source: Booher, Hsieh, Rivera, Tran, Upton, and Wu, *Higher a-Numbers in `ℤ_p`-Towers via
Counting Lattice Points*, INTEGERS 26 (2026), Article A78, Definition of `δ`. -/
noncomputable def higherANumberDelta (p d i : ℕ) : ℕ :=
  open Classical in
  if SeqLexGt (fun n => basePDigit p (towerTau p d * i) n)
      (fun n => basePDigit p (towerTau p d * i) (-1 - n)) then 0 else 1

/-- **Two values of $\delta$ for $p = 5$ and $d = 4$.** For $p = 5$ and $d = 4$, so that
$\tau = (p + 1)/d = 3/2$, the rounding indicator satisfies $\delta(1) = 1$ and $\delta(2) = 0$.

Source: Booher, Hsieh, Rivera, Tran, Upton, and Wu, *Higher a-Numbers in `ℤ_p`-Towers via
Counting Lattice Points*, INTEGERS 26 (2026), Article A78, Example 5, Table 2
(`δ(1) = 1`, `δ(2) = 0` for `p = 5`, `d = 4`). -/
theorem higherANumberDelta_five_four :
    higherANumberDelta 5 4 1 = 1 ∧ higherANumberDelta 5 4 2 = 0 := by
  constructor
  · unfold higherANumberDelta
    split_ifs with h
    · obtain ⟨m, hm, hlt⟩ := h
      rcases m with _ | m
      · norm_num [basePDigit, towerTau, zpow_neg] at hlt
      · have := hm 0 (by omega)
        norm_num [basePDigit, towerTau, zpow_neg] at this
    · rfl
  · unfold higherANumberDelta
    split_ifs with h
    · rfl
    · exact absurd ⟨0, by simp, by norm_num [basePDigit, towerTau, zpow_neg]⟩ h

/-- **A digit criterion for $\delta(i) = 1$.** Let $p$ be a prime, $d$ a divisor of $p - 1$ and
$\tau = (p + 1)/d$. For a rational $t$ and an integer $k$ write $[p^k](t)$ for the $k$-th base-$p$
digit of $t$, the residue of $\lfloor t / p^k \rfloor$ modulo $p$ in
$\lbrace 0, \dots, p - 1 \rbrace$, and let $\delta$ be the rounding indicator. If $i$ is a natural
number not divisible by $p$, then $[p^0](\tau i) < [p^{-1}](\tau i)$ if and only if $\delta(i) = 1$.

The paper states Lemma 4 for odd primes; this proof also covers $p = 2$.

Source: Jeremy Booher, Jack Hsieh, Rakesh Rivera, Vincent Tran, James Upton, and Carol Wu,
*Higher a-Numbers in `ℤ_p`-Towers via Counting Lattice Points*, INTEGERS 26 (2026), Article A78,
Lemma 4 (`integers-2026-A78-lem-4`). -/
public theorem higherANumberDelta_eq_one_iff (p d : ℕ) [Fact p.Prime] (hd : d ∣ p - 1)
    {i : ℕ} (hi : ¬ p ∣ i) :
    basePDigit p (towerTau p d * i) 0 < basePDigit p (towerTau p d * i) (-1) ↔
      higherANumberDelta p d i = 1 := by
  have hne := mt (basePDigit_towerTau_neg_one_eq_zero_iff p d hd i).mp hi
  classical
  unfold higherANumberDelta
  split
  next h =>
    obtain ⟨m, hm, hlt⟩ := h
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos fun hmpos =>
      hne (by simpa using (hm 0 hmpos).symm)
    subst m
    have hgt : basePDigit p (towerTau p d * i) (-1) < basePDigit p (towerTau p d * i) 0 := by
      simpa using hlt
    exact iff_of_false hgt.not_gt Nat.zero_ne_one
  next h =>
    have hnot : ¬ basePDigit p (towerTau p d * i) (-1) < basePDigit p (towerTau p d * i) 0 :=
      fun hgt => h ⟨0, by simp, by simpa using hgt⟩
    exact iff_of_true (lt_of_le_of_ne (le_of_not_gt hnot) (Ne.symm hne)) rfl

/-- **The denominator $\tau_D$.** For natural numbers $p$ and $d$, $\tau_D$ is the denominator in
lowest terms of the rational number $\tau = (p + 1)/d$ (when $d = 0$, $\tau$ is taken to be $0$,
so $\tau_D = 1$).

Source: Booher, Hsieh, Rivera, Tran, Upton, and Wu, *Higher a-Numbers in `ℤ_p`-Towers via
Counting Lattice Points*, INTEGERS 26 (2026), Article A78,
Notation 2 (`τ_D`). -/
def tauDen (p d : ℕ) : ℕ := (towerTau p d).den

/-- **$\tau_D = 1$ when $d = 1$.** For every natural number $p$, the denominator $\tau_D$ of
$\tau = (p + 1)/d$ in lowest terms equals $1$ when $d = 1$.

Source: Booher, Hsieh, Rivera, Tran, Upton, and Wu, *Higher a-Numbers in `ℤ_p`-Towers via
Counting Lattice Points*, INTEGERS 26 (2026), Article A78,
Notation 2 (`τ_D = 1` when `d = 1`). -/
theorem tauDen_one (p : ℕ) : tauDen p 1 = 1 := by
  simp only [tauDen, towerTau, Nat.cast_one, div_one]
  exact_mod_cast Rat.den_natCast (p + 1)

private def unitsDigit (p d i : ℕ) : ℤ := ⌊towerTau p d * (i : ℚ)⌋ % (p : ℤ)

private def fractionalDigit (p d i : ℕ) : ℤ :=
  ⌊towerTau p d * (i : ℚ) * (p : ℚ)⌋ % (p : ℤ)

private theorem delta_eq_if_digits (p d : ℕ) [Fact p.Prime] (hd : d ∣ p - 1) {i : ℕ}
    (hi : ¬ p ∣ i) :
    higherANumberDelta p d i = if unitsDigit p d i < fractionalDigit p d i then 1 else 0 := by
  have h := higherANumberDelta_eq_one_iff p d hd hi
  simp only [basePDigit, zpow_zero, div_one, zpow_neg, zpow_one, div_inv_eq_mul] at h
  change unitsDigit p d i < fractionalDigit p d i ↔ higherANumberDelta p d i = 1 at h
  by_cases hlt : unitsDigit p d i < fractionalDigit p d i
  · rw [ite_eq_left hlt, h.mp hlt]
  · rw [ite_eq_right hlt]
    have hz : higherANumberDelta p d i = 0 ∨ higherANumberDelta p d i = 1 := by
      unfold higherANumberDelta
      split <;> simp
    exact hz.resolve_right (fun h1 ↦ hlt (h.mpr h1))

private theorem unitsDigit_ne_fractionalDigit (p d : ℕ) [Fact p.Prime] (hd : d ∣ p - 1)
    {i : ℕ} (hi : ¬ p ∣ i) : unitsDigit p d i ≠ fractionalDigit p d i := by
  have h := mt (basePDigit_towerTau_neg_one_eq_zero_iff p d hd i).mp hi
  simpa only [basePDigit, zpow_zero, div_one, zpow_neg, zpow_one, div_inv_eq_mul,
    unitsDigit, fractionalDigit] using Ne.symm h

private theorem towerTau_mul_den (p d : ℕ) :
    towerTau p d * (tauDen p d : ℚ) = ((towerTau p d).num : ℚ) := by
  let x := towerTau p d
  change x * (x.den : ℚ) = (x.num : ℚ)
  have hx : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  calc
    x * (x.den : ℚ) = ((x.num : ℚ) / x.den) * x.den :=
      congrArg (fun r : ℚ ↦ r * x.den) (Rat.num_div_den x).symm
    _ = _ := div_mul_cancel₀ _ hx

private theorem towerTau_mul_integral_iff (p d i : ℕ) :
    towerTau p d * (i : ℚ) ∈ Set.range (Int.cast : ℤ → ℚ) ↔ tauDen p d ∣ i := by
  let x := towerTau p d
  change x * (i : ℚ) ∈ Set.range (Int.cast : ℤ → ℚ) ↔ x.den ∣ i
  have hx : (x.den : ℤ) ≠ 0 := by exact_mod_cast x.den_nz
  have hq : x * (i : ℚ) = (((x.num * (i : ℤ) : ℤ)) : ℚ) / (x.den : ℤ) := by
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, mul_div_right_comm, Rat.num_div_den]
  have hint : ∀ y : ℚ, y ∈ Set.range (Int.cast : ℤ → ℚ) ↔ y.den = 1 := by
    intro y
    constructor
    · rintro ⟨k, rfl⟩
      exact Rat.den_intCast k
    · intro h
      exact ⟨y.num, by simpa [h] using Rat.num_div_den y⟩
  rw [hint, hq, Rat.den_div_intCast_eq_one_iff _ _ hx]
  constructor
  · intro h
    have h' : x.den ∣ x.num.natAbs * i := by
      have h' := Int.natAbs_dvd_natAbs.mpr h
      simpa only [Int.natAbs_natCast, Int.natAbs_mul] using h'
    exact x.reduced.symm.dvd_of_dvd_mul_left h'
  · intro h
    exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr h) _

private theorem floor_intCast_sub_of_nonintegral (z : ℤ) {x : ℚ}
    (hx : x ∉ Set.range (Int.cast : ℤ → ℚ)) : ⌊(z : ℚ) - x⌋ = z - 1 - ⌊x⌋ := by
  rw [sub_eq_add_neg, Int.floor_intCast_add, Int.floor_neg,
    (Int.ceil_eq_floor_add_one_iff_notMem x).mpr hx]
  omega

private theorem emod_sub_floor {p z a : ℤ} (hp : 0 < p) (hz : p ∣ z) :
    (z - 1 - a) % p = p - 1 - a % p := by
  obtain ⟨k, hk⟩ := hz
  have ha := Int.emod_add_mul_ediv a p
  have ha0 := Int.emod_nonneg a hp.ne'
  have ha1 := Int.emod_lt_of_pos a hp
  rw [show z - 1 - a = (p - 1 - a % p) + (k - 1 - a / p) * p by
    rw [hk]; nlinarith only [ha], Int.add_mul_emod_self_right]
  exact Int.emod_eq_of_lt (by omega) (by omega)

-- When d divides p − 1, multiplying τi by p changes it by an integer.
private theorem towerTau_mul_prime_sub_integral (p d i : ℕ) [Fact p.Prime] (hd : d ∣ p - 1) :
    ∃ c : ℤ, towerTau p d * (i : ℚ) * (p : ℚ) = towerTau p d * (i : ℚ) + (c : ℚ) := by
  have hp : p.Prime := Fact.out
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr
    (ne_zero_of_dvd_ne_zero (Nat.sub_pos_of_lt hp.one_lt).ne' hd)
  obtain ⟨k, hk⟩ := hd
  have he : (p : ℚ) - 1 = (d : ℚ) * k := by
    rw [← Nat.cast_one, ← Nat.cast_sub hp.one_lt.le, hk, Nat.cast_mul]
  refine ⟨((p : ℤ) + 1) * (k : ℤ) * (i : ℤ), ?_⟩
  calc
    towerTau p d * (i : ℚ) * p =
        towerTau p d * (i : ℚ) + towerTau p d * (i : ℚ) * (p - 1) := by ring
    _ = _ := by
      rw [he]
      simp only [towerTau, Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one]
      field_simp

private theorem floor_towerTau_mul_reflect (p d : ℕ) [Fact p.Prime] (hd : d ∣ p - 1)
    {i j : ℕ} {z : ℤ}
    (hs : towerTau p d * (i : ℚ) + towerTau p d * (j : ℚ) = (z : ℚ))
    (hn : ¬ tauDen p d ∣ i) :
    ⌊towerTau p d * (j : ℚ)⌋ = z - 1 - ⌊towerTau p d * (i : ℚ)⌋ ∧
      ⌊towerTau p d * (j : ℚ) * (p : ℚ)⌋ =
        z * (p : ℤ) - 1 - ⌊towerTau p d * (i : ℚ) * (p : ℚ)⌋ := by
  have hx : towerTau p d * (i : ℚ) ∉ Set.range (Int.cast : ℤ → ℚ) :=
    fun hx ↦ hn ((towerTau_mul_integral_iff p d i).mp hx)
  have hpx : towerTau p d * (i : ℚ) * (p : ℚ) ∉ Set.range (Int.cast : ℤ → ℚ) := by
    rintro ⟨y, hy⟩
    obtain ⟨k, hk⟩ := towerTau_mul_prime_sub_integral p d i hd
    exact hx ⟨y - k, by push_cast; linarith only [hy, hk]⟩
  constructor
  · rw [show towerTau p d * (j : ℚ) = (z : ℚ) - towerTau p d * (i : ℚ) by linarith only [hs]]
    exact floor_intCast_sub_of_nonintegral z hx
  · rw [show towerTau p d * (j : ℚ) * (p : ℚ) =
        ((z * (p : ℤ) : ℤ) : ℚ) - towerTau p d * (i : ℚ) * (p : ℚ) by
      push_cast
      linear_combination (p : ℚ) * hs]
    exact floor_intCast_sub_of_nonintegral (z * p) hpx

private theorem delta_eq_zero_of_tauDen_dvd (p d : ℕ) [Fact p.Prime] (hd : d ∣ p - 1)
    {i : ℕ} (hi : ¬ p ∣ i) (hti : tauDen p d ∣ i) : higherANumberDelta p d i = 0 := by
  have hp : p.Prime := Fact.out
  have hp' : 0 < (p : ℤ) := by exact_mod_cast hp.pos
  obtain ⟨z, hz⟩ := (towerTau_mul_integral_iff p d i).mpr hti
  have hfrac : fractionalDigit p d i = 0 := by
    rw [fractionalDigit, ← hz, ← Int.cast_natCast p, ← Int.cast_mul, Int.floor_intCast]
    simp
  have hnonneg : 0 ≤ unitsDigit p d i := Int.emod_nonneg _ hp'.ne'
  rw [delta_eq_if_digits p d hd hi, hfrac, ite_eq_right (not_lt.mpr hnonneg)]

-- In either reflection, the two strict digit comparisons point in opposite directions.
private theorem delta_add_eq_one_of_digit_sums (p d : ℕ) [Fact p.Prime] (hd : d ∣ p - 1)
    {i j : ℕ} (hi : ¬ p ∣ i) (hj : ¬ p ∣ j)
    (hs : fractionalDigit p d i + fractionalDigit p d j = (p : ℤ) - 1)
    (ht : unitsDigit p d i + unitsDigit p d j = (p : ℤ) - 1 ∨
      unitsDigit p d i + unitsDigit p d j = (p : ℤ)) :
    higherANumberDelta p d i + higherANumberDelta p d j = 1 := by
  have hni := unitsDigit_ne_fractionalDigit p d hd hi
  have hnj := unitsDigit_ne_fractionalDigit p d hd hj
  rw [delta_eq_if_digits p d hd hi, delta_eq_if_digits p d hd hj]
  rcases ht with ht | ht <;> split_ifs <;> omega

/-- **Reflection symmetry of the rounding indicator.** Let $p$ be a prime, let $d$ be a natural
number dividing $p - 1$, let $\tau_D$ be the denominator of $(p + 1)/d$ in lowest terms, and let
$\delta$ be the rounding indicator for $p$ and $d$. For every natural number $i < \tau_D p$ with
$p \nmid i$: (i) if $\tau_D \nmid i$, then $\delta(i) + \delta(\tau_D p - i) = 1$; (ii) if
$\tau_D \mid i$, then $\delta(i) = \delta(\tau_D p - i) = 0$. For every natural number $j < d$
with $p \nmid j$: (iii) if $\tau_D \nmid j$, then $\delta(j) + \delta(d - j) = 1$; (iv) if
$\tau_D \mid j$, then $\delta(j) = 0$.

Source: Jeremy Booher, Jack Hsieh, Rakesh Rivera, Vincent Tran, James Upton, and Carol Wu,
*Higher a-Numbers in `ℤ_p`-Towers via Counting Lattice Points*, INTEGERS 26 (2026), Article A78,
Proposition 1 (`integers-2026-A78-prop-1`). -/
public theorem higherANumberDelta_reflection (p d : ℕ) [Fact p.Prime] (hd : d ∣ p - 1) :
    (∀ i < tauDen p d * p, ¬ p ∣ i → ¬ tauDen p d ∣ i →
        higherANumberDelta p d i + higherANumberDelta p d (tauDen p d * p - i) = 1) ∧
      (∀ i < tauDen p d * p, ¬ p ∣ i → tauDen p d ∣ i →
        higherANumberDelta p d i = 0 ∧ higherANumberDelta p d (tauDen p d * p - i) = 0) ∧
      (∀ j < d, ¬ p ∣ j → ¬ tauDen p d ∣ j →
        higherANumberDelta p d j + higherANumberDelta p d (d - j) = 1) ∧
      (∀ j < d, ¬ p ∣ j → tauDen p d ∣ j → higherANumberDelta p d j = 0) := by
  have hp : p.Prime := Fact.out
  have hp' : 0 < (p : ℤ) := by exact_mod_cast hp.pos
  have hd_pos : 0 < d := Nat.pos_of_ne_zero
    (ne_zero_of_dvd_ne_zero (Nat.sub_pos_of_lt hp.one_lt).ne' hd)
  have hd_lt : d < p := (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hd).trans_lt (by omega)
  have hdq : 0 < (d : ℚ) := by exact_mod_cast hd_pos
  let L := tauDen p d * p
  let τ := towerTau p d
  have hlp : p ∣ L := dvd_mul_left p (tauDen p d)
  have hback (i : ℕ) (hi : i < L) (hpi : ¬ p ∣ i) : ¬ p ∣ L - i := by
    intro h
    apply hpi
    rw [show i = L - (L - i) by omega]
    exact Nat.dvd_sub hlp h
  have hsumLong (i : ℕ) (hi : i < L) :
      τ * (i : ℚ) + τ * ((L - i : ℕ) : ℚ) = ((τ.num * (p : ℤ) : ℤ) : ℚ) := by
    rw [← mul_add, ← Nat.cast_add, show i + (L - i) = L by omega]
    dsimp only [L]
    rw [Nat.cast_mul, ← mul_assoc, towerTau_mul_den, Int.cast_mul, Int.cast_natCast]
  have hshort (i : ℕ) (hi : 0 < i) (hid : i < d) : 1 ≤ τ * (i : ℚ) ∧ τ * (i : ℚ) < p := by
    have hi' : (1 : ℚ) ≤ i := by exact_mod_cast hi
    have him : (i : ℚ) + 1 ≤ d := by exact_mod_cast hid
    have hdp : (d : ℚ) < p := by exact_mod_cast hd_lt
    have hpq : 0 < (p : ℚ) := by exact_mod_cast hp.pos
    have ha := mul_nonneg (show 0 ≤ (p : ℚ) + 1 by positivity) (show 0 ≤ (i : ℚ) - 1 by linarith)
    have hb := mul_nonneg (show 0 ≤ (p : ℚ) + 1 by positivity)
      (show 0 ≤ (d : ℚ) - i - 1 by linarith)
    change 1 ≤ ((p : ℚ) + 1) / d * i ∧ ((p : ℚ) + 1) / d * i < p
    rw [div_mul_eq_mul_div, le_div_iff₀ hdq, div_lt_iff₀ hdq]
    exact ⟨by nlinarith only [ha, hdp], by nlinarith only [hb, hdp]⟩
  have shortUnits (i : ℕ) (hi : 0 < i) (hid : i < d) : unitsDigit p d i = ⌊τ * (i : ℚ)⌋ := by
    have h := hshort i hi hid
    apply Int.emod_eq_of_lt
    · exact Int.floor_nonneg.mpr (zero_le_one.trans h.1)
    · apply Int.floor_lt.mpr
      exact_mod_cast h.2
  have hfrac (i j : ℕ) (z : ℤ) (hfloor :
      ⌊τ * (j : ℚ) * (p : ℚ)⌋ = z * (p : ℤ) - 1 - ⌊τ * (i : ℚ) * (p : ℚ)⌋) :
      fractionalDigit p d i + fractionalDigit p d j = (p : ℤ) - 1 := by
    have h : (p : ℤ) ∣ z * (p : ℤ) := dvd_mul_left _ _
    change ⌊τ * (i : ℚ) * (p : ℚ)⌋ % (p : ℤ) +
      ⌊τ * (j : ℚ) * (p : ℚ)⌋ % (p : ℤ) = (p : ℤ) - 1
    rw [hfloor, emod_sub_floor hp' h]
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi hpi hti
    have h := floor_towerTau_mul_reflect p d hd (hsumLong i hi) hti
    have he : unitsDigit p d i + unitsDigit p d (L - i) = (p : ℤ) - 1 := by
      have hdiv : (p : ℤ) ∣ τ.num * (p : ℤ) := dvd_mul_left _ _
      have hfloor : ⌊τ * ((L - i : ℕ) : ℚ)⌋ = τ.num * (p : ℤ) - 1 - ⌊τ * (i : ℚ)⌋ := h.1
      change ⌊τ * (i : ℚ)⌋ % (p : ℤ) + ⌊τ * ((L - i : ℕ) : ℚ)⌋ % (p : ℤ) = (p : ℤ) - 1
      rw [hfloor, emod_sub_floor hp' hdiv]
      ring
    exact delta_add_eq_one_of_digit_sums p d hd hpi (hback i hi hpi)
      (hfrac i (L - i) (τ.num * p) h.2) (Or.inl he)
  · intro i hi hpi hti
    have hl : tauDen p d ∣ L := dvd_mul_right (tauDen p d) p
    exact ⟨delta_eq_zero_of_tauDen_dvd p d hd hpi hti,
      delta_eq_zero_of_tauDen_dvd p d hd (hback i hi hpi) (Nat.dvd_sub hl hti)⟩
  · intro j hj hpj htj
    have hj0 : 0 < j := Nat.pos_of_ne_zero (fun h ↦ hpj (h ▸ dvd_zero p))
    have hdp : 0 < d - j := by omega
    have hpdj : ¬ p ∣ d - j := fun h ↦ (not_le_of_gt (by omega : d - j < p)) (Nat.le_of_dvd hdp h)
    have hsum : τ * (j : ℚ) + τ * ((d - j : ℕ) : ℚ) = (((p : ℤ) + 1 : ℤ) : ℚ) := by
      rw [← mul_add, ← Nat.cast_add, show j + (d - j) = d by omega]
      change ((p : ℚ) + 1) / d * d = _
      simpa only [Int.cast_add, Int.cast_natCast, Int.cast_one] using
        (div_mul_cancel₀ ((p : ℚ) + 1) hdq.ne')
    have hfl := floor_towerTau_mul_reflect p d hd hsum htj
    have hu : unitsDigit p d j + unitsDigit p d (d - j) = (p : ℤ) := by
      have hfloor : ⌊τ * ((d - j : ℕ) : ℚ)⌋ = (p : ℤ) + 1 - 1 - ⌊τ * (j : ℚ)⌋ := hfl.1
      rw [shortUnits j hj0 hj, shortUnits (d - j) hdp (by omega), hfloor]
      ring
    exact delta_add_eq_one_of_digit_sums p d hd hpj hpdj
      (hfrac j (d - j) ((p : ℤ) + 1) hfl.2) (Or.inr hu)
  · intro j _ hpj htj
    exact delta_eq_zero_of_tauDen_dvd p d hd hpj htj

end

end MetaMathlibExt
