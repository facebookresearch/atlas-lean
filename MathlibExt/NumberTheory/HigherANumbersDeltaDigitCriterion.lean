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

For Theorem 3, multiplying the index by `p` inserts one copy of the constant fractional digit
at the start of the integer stream. The modified indicator `δ₀` has period `τ_D * p`, where
`τ_D` is the denominator of `τ`; on `0 ≤ i ≤ τ_D * p`, its values at `i` and `τ_D * p - i`
sum to one unless `p` or `τ_D` divides `i`, when both values are zero.

## References

* Jeremy Booher, Jack Hsieh, Rakesh Rivera, Vincent Tran, James Upton, and Carol Wu,
  *Higher a-Numbers in `ℤ_p`-Towers via Counting Lattice Points*, INTEGERS 26 (2026),
  Article A78, pp. 1–28, Equation (1), Definition 7, Lemmas 3 and 4, and Example 5 (Table 2).
  Proposition 1 (pp. 12–13) uses the complement argument from the paper.
  Theorem 3 (pp. 13–14) uses Corollary 2 and the same reflection identities.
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

/-- **A first-difference criterion for $\delta(i) = 0$.** For natural numbers $p$, $d$ and $i$,
$\delta(i)$ vanishes exactly when the first differing digit of the two base-$p$ streams of
$\tau i$ is larger in the integer stream than in the fractional stream. -/
public lemma higherANumberDelta_eq_zero_iff (p d i : ℕ) :
    higherANumberDelta p d i = 0 ↔
      ∃ m : ℕ, (∀ j < m, basePDigit p (towerTau p d * i) j =
        basePDigit p (towerTau p d * i) (-1 - j)) ∧
        basePDigit p (towerTau p d * i) (-1 - m) < basePDigit p (towerTau p d * i) m := by
  classical
  unfold higherANumberDelta
  split <;> simp_all [SeqLexGt]

private theorem higherANumberDelta_eq_zero_or_one (p d i : ℕ) :
    higherANumberDelta p d i = 0 ∨ higherANumberDelta p d i = 1 := by
  unfold higherANumberDelta
  split <;> simp

private theorem higherANumberDelta_eq_of_eq_zero_iff {p d i j : ℕ}
    (h : higherANumberDelta p d i = 0 ↔ higherANumberDelta p d j = 0) :
    higherANumberDelta p d i = higherANumberDelta p d j := by
  rcases higherANumberDelta_eq_zero_or_one p d i with hi | hi <;>
    rcases higherANumberDelta_eq_zero_or_one p d j with hj | hj <;> simp_all

private theorem basePDigit_eq_floor_mul_zpow (p : ℕ) (x : ℚ) (k : ℤ) :
    basePDigit p x k = ⌊x * (p : ℚ) ^ (-k)⌋ % p := by
  simpa only [neg_neg] using basePDigit_neg_eq_floor_emod p x (-k)

private theorem towerTau_eq (p d : ℕ) : towerTau p d = ((p : ℚ) + 1) / d := by
  simpa using towerTau_mul_natCast p d 1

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
      · norm_num [basePDigit_eq_floor_mul_zpow, towerTau_eq] at hlt
      · have := hm 0 (by omega)
        norm_num [basePDigit_eq_floor_mul_zpow, towerTau_eq] at this
    · rfl
  · unfold higherANumberDelta
    split_ifs with h
    · rfl
    · exact absurd ⟨0, by simp, by norm_num [basePDigit_eq_floor_mul_zpow, towerTau_eq]⟩ h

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
  simp only [tauDen, towerTau_eq, Nat.cast_one, div_one]
  exact_mod_cast Rat.den_natCast (p + 1)

private def unitsDigit (p d i : ℕ) : ℤ := ⌊towerTau p d * (i : ℚ)⌋ % (p : ℤ)

private def fractionalDigit (p d i : ℕ) : ℤ :=
  ⌊towerTau p d * (i : ℚ) * (p : ℚ)⌋ % (p : ℤ)

private theorem delta_eq_if_digits (p d : ℕ) [Fact p.Prime] (hd : d ∣ p - 1) {i : ℕ}
    (hi : ¬ p ∣ i) :
    higherANumberDelta p d i = if unitsDigit p d i < fractionalDigit p d i then 1 else 0 := by
  have h := higherANumberDelta_eq_one_iff p d hd hi
  simp only [basePDigit_eq_floor_mul_zpow, neg_zero, zpow_zero, mul_one, neg_neg, zpow_one] at h
  change unitsDigit p d i < fractionalDigit p d i ↔ higherANumberDelta p d i = 1 at h
  by_cases hlt : unitsDigit p d i < fractionalDigit p d i
  · rw [ite_eq_left hlt, h.mp hlt]
  · rw [ite_eq_right hlt]
    exact (higherANumberDelta_eq_zero_or_one p d i).resolve_right (fun h1 ↦ hlt (h.mpr h1))

private theorem unitsDigit_ne_fractionalDigit (p d : ℕ) [Fact p.Prime] (hd : d ∣ p - 1)
    {i : ℕ} (hi : ¬ p ∣ i) : unitsDigit p d i ≠ fractionalDigit p d i := by
  have h := mt (basePDigit_towerTau_neg_one_eq_zero_iff p d hd i).mp hi
  simpa only [basePDigit_eq_floor_mul_zpow, neg_zero, zpow_zero, mul_one, neg_neg, zpow_one,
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

/-- **Integrality of multiples of the tower ratio.** For natural numbers $p$, $d$ and $i$,
$\tau i$ is an integer exactly when the reduced denominator $\tau_D$ divides $i$. -/
public lemma towerTau_mul_integral_iff (p d i : ℕ) :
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
      simp only [towerTau_mul_natCast, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one]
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
    dsimp only [τ]
    rw [towerTau_mul_natCast, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      le_div_iff₀ hdq, div_lt_iff₀ hdq]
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
      dsimp only [τ]
      rw [towerTau_mul_natCast, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        mul_div_cancel_right₀ _ hdq.ne', Int.cast_add, Int.cast_natCast, Int.cast_one]
    have hfl := floor_towerTau_mul_reflect p d hd hsum htj
    have hu : unitsDigit p d j + unitsDigit p d (d - j) = (p : ℤ) := by
      have hfloor : ⌊τ * ((d - j : ℕ) : ℚ)⌋ = (p : ℤ) + 1 - 1 - ⌊τ * (j : ℚ)⌋ := hfl.1
      rw [shortUnits j hj0 hj, shortUnits (d - j) hdp (by omega), hfloor]
      ring
    exact delta_add_eq_one_of_digit_sums p d hd hpj hpdj
      (hfrac j (d - j) ((p : ℤ) + 1) hfl.2) (Or.inr hu)
  · intro j _ hpj htj
    exact delta_eq_zero_of_tauDen_dvd p d hd hpj htj


/-- **The variant $\delta_0$ of the rounding indicator.** For natural numbers $p$, $d$ and $i$, with
$\delta$ the rounding indicator for $p$ and $d$, the value $\delta_0(i)$ is $0$ if $p \mid i$, and
$\delta(i)$ otherwise.

Source: Booher, Hsieh, Rivera, Tran, Upton, and Wu, *Higher a-Numbers in `ℤ_p`-Towers via
Counting Lattice Points*, INTEGERS 26 (2026), Article A78,
Definition of `δ₀`. -/
noncomputable def higherANumberDeltaZero (p d i : ℕ) : ℕ :=
  if p ∣ i then 0 else higherANumberDelta p d i

/-- **Vanishing of $\delta_0$ on multiples of $p$.** For natural numbers $p$, $d$ and $i$
with $p \mid i$, the modified indicator $\delta_0(i)$ is zero. -/
public lemma higherANumberDeltaZero_eq_zero_of_dvd {p d i : ℕ} (hi : p ∣ i) :
    higherANumberDeltaZero p d i = 0 := by
  simp [higherANumberDeltaZero, hi]

/-- **Agreement of $\delta_0$ and $\delta$ off multiples of $p$.** For natural numbers $p$,
$d$ and $i$ with $p \nmid i$, the modified indicator equals the original indicator. -/
public lemma higherANumberDeltaZero_eq_of_not_dvd {p d i : ℕ} (hi : ¬ p ∣ i) :
    higherANumberDeltaZero p d i = higherANumberDelta p d i := by
  simp [higherANumberDeltaZero, hi]

/-- **The indicator $\delta_0$ vanishes at $0$.** For all natural numbers $p$ and $d$, the variant
$\delta_0$ of the rounding indicator for $p$ and $d$ satisfies $\delta_0(0) = 0$.

Source: Booher, Hsieh, Rivera, Tran, Upton, and Wu, *Higher a-Numbers in `ℤ_p`-Towers via
Counting Lattice Points*, INTEGERS 26 (2026), Article A78,
Definition of `δ₀` (`δ₀(0) = 0`). -/
theorem higherANumberDeltaZero_zero (p d : ℕ) : higherANumberDeltaZero p d 0 = 0 := by
  exact higherANumberDeltaZero_eq_zero_of_dvd (dvd_zero p)

private theorem basePDigit_towerTau_neg_natCast (p d : ℕ) [Fact p.Prime]
    (hd : d ∣ p - 1) (i n : ℕ) :
    basePDigit p (towerTau p d * i) (-1 - (n : ℤ)) =
      basePDigit p (towerTau p d * i) (-1) := by
  by_cases hi : i = 0
  · simp [hi, basePDigit_eq_floor_mul_zpow]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← ih, towerTau_mul_natCast]
    have h := basePDigit_div_periodic_one p d hd ((p + 1) * i)
      (Nat.mul_pos (Nat.succ_pos _) (Nat.pos_of_ne_zero hi)) ((n : ℤ) + 1) (by omega)
    convert h using 2 <;> omega

private theorem basePDigit_mul_base (p : ℕ) (hp : p ≠ 0) (x : ℚ) (k : ℤ) :
    basePDigit p (x * p) k = basePDigit p x (k - 1) := by
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  rw [basePDigit_eq_floor_mul_zpow, basePDigit_eq_floor_mul_zpow, neg_sub, sub_eq_add_neg,
    zpow_add₀ hpq, zpow_one, mul_assoc]

private theorem higherANumberDelta_mul_prime (p d : ℕ) [Fact p.Prime]
    (hd : d ∣ p - 1) (i : ℕ) : higherANumberDelta p d (p * i) = higherANumberDelta p d i := by
  have hp : p.Prime := Fact.out
  let x : ℚ := towerTau p d * i
  let a : ℕ → ℤ := fun n => basePDigit p x n
  let c := basePDigit p x (-1)
  have hmul : towerTau p d * ((p * i : ℕ) : ℚ) = x * p := by
    simp only [x, Nat.cast_mul, mul_left_comm (towerTau p d), mul_assoc, mul_comm (p : ℚ)]
  have hfrac (n : ℕ) : basePDigit p (towerTau p d * i) (-1 - n) = c :=
    basePDigit_towerTau_neg_natCast p d hd i n
  have hfrac' (n : ℕ) : basePDigit p (x * p) (-1 - n) = c := by
    rw [basePDigit_mul_base p hp.ne_zero, show (-1 : ℤ) - n - 1 = -1 - (↑(n + 1) : ℤ) by omega]
    exact hfrac (n + 1)
  have hhead : basePDigit p (x * p) 0 = c := by
    simpa [c] using basePDigit_mul_base p hp.ne_zero x 0
  have htail (n : ℕ) : basePDigit p (x * p) (↑(n + 1) : ℤ) = a n := by
    rw [basePDigit_mul_base p hp.ne_zero, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  have hcmp :
      (∃ m : ℕ, (∀ j < m, basePDigit p (x * p) j = c) ∧ c < basePDigit p (x * p) m) ↔
        ∃ m : ℕ, (∀ j < m, a j = c) ∧ c < a m := by
    constructor
    · rintro ⟨m, hm, hlt⟩
      cases m with
      | zero => exact (lt_irrefl c (hhead ▸ hlt)).elim
      | succ m => exact ⟨m, fun j hj => htail j ▸ hm (j + 1) (Nat.succ_lt_succ hj),
          htail m ▸ hlt⟩
    · rintro ⟨m, hm, hlt⟩
      refine ⟨m + 1, ?_, htail m ▸ hlt⟩
      intro j hj
      cases j with
      | zero => exact hhead
      | succ j => exact (htail j).trans (hm j (Nat.lt_of_succ_lt_succ hj))
  apply higherANumberDelta_eq_of_eq_zero_iff
  simpa only [higherANumberDelta_eq_zero_iff, hmul, hfrac, hfrac', a] using hcmp

private theorem higherANumberDelta_add_tauDen_mul (p d : ℕ) [Fact p.Prime]
    (hd : d ∣ p - 1) {i : ℕ} (hi : ¬ p ∣ i) (hi' : ¬ p ∣ i + tauDen p d * p) :
    higherANumberDelta p d (i + tauDen p d * p) = higherANumberDelta p d i := by
  let x := towerTau p d * (i : ℚ)
  let z := (towerTau p d).num
  have hshift : towerTau p d * ((i + tauDen p d * p : ℕ) : ℚ) = x + (z * (p : ℤ) : ℤ) := by
    rw [Nat.cast_add, mul_add, Nat.cast_mul, ← mul_assoc, towerTau_mul_den, Int.cast_mul,
      Int.cast_natCast]
  have hu : unitsDigit p d (i + tauDen p d * p) = unitsDigit p d i := by
    change ⌊towerTau p d * ((i + tauDen p d * p : ℕ) : ℚ)⌋ % (p : ℤ) = ⌊x⌋ % (p : ℤ)
    rw [hshift, Int.floor_add_intCast, Int.add_mul_emod_self_right]
  have hf : fractionalDigit p d (i + tauDen p d * p) = fractionalDigit p d i := by
    change ⌊towerTau p d * ((i + tauDen p d * p : ℕ) : ℚ) * p⌋ % (p : ℤ) =
      ⌊x * p⌋ % (p : ℤ)
    rw [hshift, add_mul, ← Int.cast_natCast p, ← Int.cast_mul, Int.floor_add_intCast,
      Int.add_mul_emod_self_right]
  rw [delta_eq_if_digits p d hd hi', delta_eq_if_digits p d hd hi, hu, hf]

/-- **Periodicity and reflection of $\delta$ and $\delta_0$.** Let $p$ be a prime and $d$ a divisor
of $p - 1$, let $\tau_D$ be the denominator of $\tau = (p + 1)/d$ in lowest terms, let $\delta$ be
the rounding indicator, and let $\delta_0(i)$ be $0$ if $p \mid i$ and $\delta(i)$ otherwise. Then
for all natural numbers $i$ and $n$: (i) $\delta(p^n i) = \delta(i)$;
(ii) $\delta_0(i) = \delta_0(i + \tau_D p)$; (iii) if $i \le \tau_D p$, $\tau_D \nmid i$ and
$p \nmid i$, then $\delta_0(i) + \delta_0(\tau_D p - i) = 1$; (iv) if $i \le \tau_D p$ and
at least one of $\tau_D \mid i$ and $p \mid i$ holds, then $\delta_0(i) = 0$ and
$\delta_0(\tau_D p - i) = 0$.

The bound $i \le \tau_D p$ in (iii) and (iv) makes $\tau_D p - i$ the natural number the
paper means; the paper's positivity of $i$ and $n$ is dropped (the claims hold at $0$).

Source: Jeremy Booher, Jack Hsieh, Rakesh Rivera, Vincent Tran, James Upton, and Carol Wu,
*Higher a-Numbers in `ℤ_p`-Towers via Counting Lattice Points*, INTEGERS 26 (2026), Article A78,
Theorem 3 (`integers-2026-A78-thm-3`). -/
public theorem higherANumberDelta_periodicity (p d : ℕ) [Fact p.Prime] (hd : d ∣ p - 1) :
    (∀ i n : ℕ, higherANumberDelta p d (p ^ n * i) = higherANumberDelta p d i) ∧
      (∀ i : ℕ, higherANumberDeltaZero p d i = higherANumberDeltaZero p d (i + tauDen p d * p)) ∧
      (∀ i ≤ tauDen p d * p, ¬ tauDen p d ∣ i → ¬ p ∣ i →
        higherANumberDeltaZero p d i + higherANumberDeltaZero p d (tauDen p d * p - i) = 1) ∧
      (∀ i ≤ tauDen p d * p, (tauDen p d ∣ i ∨ p ∣ i) →
        higherANumberDeltaZero p d i = 0 ∧
          higherANumberDeltaZero p d (tauDen p d * p - i) = 0) := by
  have hdiv : p ∣ tauDen p d * p := dvd_mul_left p _
  have href := higherANumberDelta_reflection p d hd
  have hnot (i : ℕ) (hi : i ≤ tauDen p d * p) (hpi : ¬ p ∣ i) :
      ¬ p ∣ tauDen p d * p - i := by
    intro h
    exact hpi (by simpa [Nat.sub_sub_self hi] using Nat.dvd_sub hdiv h)
  have hlt (i : ℕ) (hi : i ≤ tauDen p d * p) (hpi : ¬ p ∣ i) : i < tauDen p d * p :=
    lt_of_le_of_ne hi (fun e => hpi (e ▸ hdiv))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, higherANumberDelta_mul_prime p d hd, ih]
  · intro i
    have hiff : p ∣ i + tauDen p d * p ↔ p ∣ i := (Nat.dvd_add_iff_left hdiv).symm
    by_cases hi : p ∣ i
    · rw [higherANumberDeltaZero_eq_zero_of_dvd hi,
        higherANumberDeltaZero_eq_zero_of_dvd (hiff.mpr hi)]
    · have hi' := mt hiff.mp hi
      rw [higherANumberDeltaZero_eq_of_not_dvd hi, higherANumberDeltaZero_eq_of_not_dvd hi',
        higherANumberDelta_add_tauDen_mul p d hd hi hi']
  · intro i hi ht hp
    rw [higherANumberDeltaZero_eq_of_not_dvd hp,
      higherANumberDeltaZero_eq_of_not_dvd (hnot i hi hp)]
    exact href.1 i (hlt i hi hp) hp ht
  · intro i hi h
    by_cases hp : p ∣ i
    · exact ⟨higherANumberDeltaZero_eq_zero_of_dvd hp,
        higherANumberDeltaZero_eq_zero_of_dvd (Nat.dvd_sub hdiv hp)⟩
    · rw [higherANumberDeltaZero_eq_of_not_dvd hp,
        higherANumberDeltaZero_eq_of_not_dvd (hnot i hi hp)]
      exact href.2.1 i (hlt i hi hp) hp (h.resolve_right hp)

end

end MetaMathlibExt
