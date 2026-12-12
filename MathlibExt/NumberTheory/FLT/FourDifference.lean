/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.NumberTheory.FLT.Four
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fermat's equation $x^4 - y^4 = z^2$

Fermat proved by descent that a difference of two fourth powers of positive integers is never
a square. This file proves that theorem and the consequences that Keith Conrad derives from it
together with Fermat's companion theorem on $x^4 + y^4 = z^2$ (Mathlib's `not_fermat_42`):

* `Int.not_pow_four_sub_pow_four_eq_sq`: there are no positive integers $x, y, z$ with
  $x^4 - y^4 = z^2$;
* `Rat.eq_zero_or_eq_zero_of_pow_four_sub_pow_four_eq_sq`: every rational solution of
  $x^4 - y^4 = z^2$ has $y = 0$ or $z = 0$;
* `PythagoreanTriple.not_two_isSquare`: no Pythagorean triple has two of its terms squares;
* `Nat.exists_sum_Icc_eq_pow_four_iff`: the only positive integer $m$ for which
  $1 + 2 + \dots + m$ is a fourth power is $m = 1$;
* `Rat.sq_eq_pow_three_sub_self_iff`: the only rational points of $y^2 = x^3 - x$ are $(0, 0)$
  and $(\pm 1, 0)$;
* `Rat.not_exists_right_triangle_area_one`: no right triangle with rational sides has area $1$,
  that is, $1$ is not a congruent number (Fermat).

The descent follows Conrad's proof: a primitive solution with $z$ odd produces, through the
parametrization of primitive Pythagorean triples (Mathlib's
`PythagoreanTriple.coprime_classification'`) applied twice, a primitive solution with $z$ odd and
a smaller $x$; a primitive solution with $z$ even produces one with $z$ odd. The rational points
of $y^2 = x^3 - x$ are found from the rational case through the identity
$(x^2 + 1)^4 - (2y)^4 = \bigl((x^2 - 2x - 1)(x^2 + 2x - 1)\bigr)^2$ on that curve, and the
congruent-number statement through $c^4 - (2ab)^2 = (a^2 - b^2)^2$ when $a^2 + b^2 = c^2$.

All auxiliary lemmas are private.

## References

* Keith Conrad, *Proofs by descent*, expository note,
  https://kconrad.math.uconn.edu/blurbs/ugradnumthy/descent.pdf, Theorem 3.10 and
  Corollaries 3.12, 3.13, 3.14 and 3.19.
* Keith Conrad, *The congruent number problem*, expository note,
  https://kconrad.math.uconn.edu/blurbs/ugradnumthy/congnumber.pdf, Definition 1.1 and
  Theorem 2.1.
-/

@[expose] public section

namespace FermatQuarticDifference

/-- If $\gcd(x, y) = 1$ and $y^4 + z^2 = x^4$, then $\gcd(z, y^2) = 1$. -/
private theorem gcd_sq_eq_one {x y z : ℤ} (hxy : Int.gcd x y = 1)
    (h : y ^ 4 + z ^ 2 = x ^ 4) : Int.gcd z (y ^ 2) = 1 := by
  rw [← Int.isCoprime_iff_gcd_eq_one] at hxy ⊢
  have h1 : IsCoprime (y ^ 4) (x ^ 4) := hxy.symm.pow
  have h2 : IsCoprime (y ^ 4) (z ^ 2) := by
    rw [← h] at h1
    have : IsCoprime (y ^ 4) (z ^ 2 + y ^ 4 * 1) := by simpa [add_comm] using h1
    exact IsCoprime.add_mul_left_right_iff.mp this
  have h3 : IsCoprime y z := (IsCoprime.pow_iff (by norm_num) (by norm_num)).mp h2
  exact (IsCoprime.pow_right (n := 2) h3.symm)

/-- Positive coprime integers whose product is a square are squares of positive integers. -/
private theorem exists_pos_sq_of_mul_eq_sq {a b c : ℤ} (hab : Int.gcd a b = 1) (ha : 0 < a)
    (h : a * b = c ^ 2) : ∃ e : ℤ, 0 < e ∧ a = e ^ 2 := by
  obtain ⟨e, he | he⟩ := Int.sq_of_gcd_eq_one hab h
  · refine ⟨|e|, ?_, by rw [sq_abs]; exact he⟩
    rcases eq_or_ne e 0 with rfl | he0
    · simp at he; omega
    · exact abs_pos.mpr he0
  · nlinarith [sq_nonneg e]

/-- The descent step, Case 1 of Conrad's proof: there is no primitive solution of
$y^4 + z^2 = x^4$ with $x, y > 0$ and $z$ odd. -/
private theorem descent_odd : ∀ (n : ℕ) (x y z : ℤ), x.natAbs = n → 0 < x → 0 < y → Odd z →
    Int.gcd x y = 1 → y ^ 4 + z ^ 2 = x ^ 4 → False := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x y z hn hx hy hz hxy h
  -- The descent from a parametrization `x = a ^ 2 + b ^ 2`, `y ^ 2 = 4ab(a ^ 2 - b ^ 2)`.
  have key : ∀ a b : ℤ, Int.gcd a b = 1 → 0 ≤ a → 0 < a * b → Odd (a ^ 2 - b ^ 2) →
      y ^ 2 = 4 * a * b * (a ^ 2 - b ^ 2) → x = a ^ 2 + b ^ 2 → False := by
    intro a b hab ha hab0 hodd hy2 hxab
    have ha0 : 0 < a := by
      rcases ha.lt_or_eq with ha | ha
      · exact ha
      · rw [← ha] at hab0; simp at hab0
    have hb0 : 0 < b := pos_of_mul_pos_right hab0 ha0.le
    have hd0 : 0 < a ^ 2 - b ^ 2 := by
      have hy2pos : 0 < y ^ 2 := by positivity
      have h4 : 0 < 4 * a * b := by positivity
      rw [hy2] at hy2pos
      exact pos_of_mul_pos_right hy2pos h4.le
    -- `y` is even.
    have h2y : (2 : ℤ) ∣ y := by
      have : (2 : ℤ) ∣ y ^ 2 := ⟨2 * a * b * (a ^ 2 - b ^ 2), by rw [hy2]; ring⟩
      exact Int.prime_two.dvd_of_dvd_pow this
    obtain ⟨w, rfl⟩ := h2y
    have hw : (a * b) * (a ^ 2 - b ^ 2) = w ^ 2 := by nlinarith
    -- Coprimality of the three factors.
    have hcab : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.mpr hab
    have hca : IsCoprime a (a ^ 2 - b ^ 2) := by
      have : IsCoprime a (-b ^ 2) := (hcab.pow_right (n := 2)).neg_right
      have h' : a ^ 2 - b ^ 2 = -b ^ 2 + a * a := by ring
      rw [h']
      exact IsCoprime.add_mul_left_right_iff.mpr this
    have hcb : IsCoprime b (a ^ 2 - b ^ 2) := by
      have : IsCoprime b (a ^ 2) := (hcab.symm.pow_right (n := 2))
      have h' : a ^ 2 - b ^ 2 = a ^ 2 + b * (-b) := by ring
      rw [h']
      exact IsCoprime.add_mul_left_right_iff.mpr this
    have hcabd : Int.gcd (a * b) (a ^ 2 - b ^ 2) = 1 :=
      Int.isCoprime_iff_gcd_eq_one.mp (hca.mul_left hcb)
    obtain ⟨c, -, hc⟩ := exists_pos_sq_of_mul_eq_sq hcabd (mul_pos ha0 hb0) hw
    obtain ⟨d, hd, hdd⟩ := exists_pos_sq_of_mul_eq_sq
      (by rw [Int.gcd_comm]; exact hcabd) hd0 (by rw [mul_comm]; exact hw)
    obtain ⟨e, he, hee⟩ := exists_pos_sq_of_mul_eq_sq hab ha0 hc
    obtain ⟨f, hf, hff⟩ := exists_pos_sq_of_mul_eq_sq
      (by rw [Int.gcd_comm]; exact hab) hb0 (by rw [mul_comm]; exact hc)
    -- The smaller solution `(e, f, d)`.
    have hef : Int.gcd e f = 1 := by
      rw [← Int.isCoprime_iff_gcd_eq_one]
      rw [hee, hff] at hcab
      exact (IsCoprime.pow_iff (by norm_num) (by norm_num)).mp hcab
    have hdodd : Odd d := by
      rw [hdd] at hodd
      exact (Int.odd_pow.mp hodd).resolve_right (by norm_num)
    have heq : f ^ 4 + d ^ 2 = e ^ 4 := by
      have : f ^ 4 + d ^ 2 = b ^ 2 + (a ^ 2 - b ^ 2) := by rw [hdd, hff]; ring
      rw [this, hee]; ring
    have hlt : e.natAbs < n := by
      rw [← hn]
      have hea : e ≤ a := by nlinarith
      have hax : a < x := by nlinarith
      omega
    exact ih _ hlt e f d rfl he hf hdodd hef heq
  -- First parametrization, of the triple `(z, y ^ 2, x ^ 2)`.
  have hpt : PythagoreanTriple z (y ^ 2) (x ^ 2) := by
    unfold PythagoreanTriple; linear_combination h
  obtain ⟨k, l, hz, hy2, hx2, hkl, hpar, hk⟩ := hpt.coprime_classification'
    (gcd_sq_eq_one hxy h) (Int.odd_iff.mp hz) (by positivity)
  have hkl0 : 0 < k * l := by
    have : 0 < y ^ 2 := by positivity
    nlinarith
  have hk0 : 0 < k := by
    rcases hk.lt_or_eq with hk | hk
    · exact hk
    · rw [← hk] at hkl0; simp at hkl0
  -- Second parametrization, of the triple `(k, l, x)` or `(l, k, x)`.
  have hpt' : PythagoreanTriple k l x := by
    unfold PythagoreanTriple; linear_combination hx2.symm
  rcases hpar with ⟨hk2, hl2⟩ | ⟨hk2, hl2⟩
  · obtain ⟨a, b, hl, hk', hxab, hab, -, ha⟩ := hpt'.symm.coprime_classification'
      (by rw [Int.gcd_comm]; exact hkl) hl2 hx
    refine key a b hab ha ?_ ?_ ?_ hxab
    · nlinarith
    · rw [← hl]; exact Int.odd_iff.mpr hl2
    · rw [hy2, hk', hl]; ring
  · obtain ⟨a, b, hk', hl, hxab, hab, -, ha⟩ := hpt'.coprime_classification' hkl hk2 hx
    refine key a b hab ha ?_ ?_ ?_ hxab
    · nlinarith
    · rw [← hk']; exact Int.odd_iff.mpr hk2
    · rw [hy2, hk', hl]; ring

/-- Case 2 of Conrad's proof: there is no primitive solution of $y^4 + z^2 = x^4$ with
$x, y, z > 0$ and $z$ even. -/
private theorem descent_even {x y z : ℤ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hze : Even z)
    (hxy : Int.gcd x y = 1) (h : y ^ 4 + z ^ 2 = x ^ 4) : False := by
  have hyodd : Odd y := by
    rcases Int.even_or_odd y with hye | hyo
    · exfalso
      obtain ⟨u, rfl⟩ := hye
      obtain ⟨v, rfl⟩ := hze
      have h2x : (2 : ℤ) ∣ x := by
        have : (2 : ℤ) ∣ x ^ 4 := ⟨8 * u ^ 4 + 2 * v ^ 2, by rw [← h]; ring⟩
        exact Int.prime_two.dvd_of_dvd_pow this
      have : (2 : ℤ) ∣ (Int.gcd x (u + u) : ℤ) := Int.dvd_coe_gcd h2x ⟨u, by ring⟩
      rw [hxy] at this
      norm_num at this
    · exact hyo
  have hxodd : Odd x := by
    have : Odd (x ^ 4) := by
      rw [← h]
      exact hyodd.pow.add_even (hze.pow_of_ne_zero two_ne_zero)
    exact (Int.odd_pow.mp this).resolve_right (by norm_num)
  -- Parametrize the triple `(y ^ 2, z, x ^ 2)`.
  have hcop : Int.gcd (y ^ 2) z = 1 := by
    rw [Int.gcd_comm]; exact gcd_sq_eq_one hxy h
  have hpt : PythagoreanTriple (y ^ 2) z (x ^ 2) := by
    unfold PythagoreanTriple; linear_combination h
  obtain ⟨m, n, hy2, hzmn, hx2, hmn, -, hm⟩ := hpt.coprime_classification' hcop
    (Int.odd_iff.mp hyodd.pow) (by positivity)
  have hmn0 : 0 < m * n := by nlinarith
  have hm0 : 0 < m := by
    rcases hm.lt_or_eq with hm | hm
    · exact hm
    · rw [← hm] at hmn0; simp at hmn0
  have hn0 : 0 < n := pos_of_mul_pos_right hmn0 hm0.le
  refine descent_odd m.natAbs m n (x * y) rfl hm0 hn0 (hxodd.mul hyodd) hmn ?_
  have : (x * y) ^ 2 = (m ^ 2 + n ^ 2) * (m ^ 2 - n ^ 2) := by
    rw [mul_pow, hx2, hy2]
  rw [this]; ring

/-- There are no positive integers $x, y, z$ with $y^4 + z^2 = x^4$. -/
private theorem not_pos {x y z : ℤ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : y ^ 4 + z ^ 2 = x ^ 4) : False := by
  have hg : 0 < Int.gcd x y := Int.gcd_pos_of_ne_zero_left y hx.ne'
  obtain ⟨g, x', y', hg0, hxy', rfl, rfl⟩ := Int.exists_gcd_one' hg
  have hgz : ((g : ℤ) ^ 2) ^ 2 ∣ z ^ 2 :=
    ⟨x' ^ 4 - y' ^ 4, by linear_combination h⟩
  obtain ⟨z', rfl⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd two_ne_zero).mp hgz
  have hg' : (0 : ℤ) < g := by exact_mod_cast hg0
  have hx' : 0 < x' := pos_of_mul_pos_left hx hg'.le
  have hy' : 0 < y' := pos_of_mul_pos_left hy hg'.le
  have hz' : 0 < z' := pos_of_mul_pos_right hz (by positivity)
  have h' : y' ^ 4 + z' ^ 2 = x' ^ 4 := by
    have hg4 : (g : ℤ) ^ 4 ≠ 0 := by positivity
    apply mul_left_cancel₀ hg4
    linear_combination h
  rcases Int.even_or_odd z' with hze | hzo
  · exact descent_even hx' hy' hz' hze hxy' h'
  · exact descent_odd x'.natAbs x' y' z' rfl hx' hy' hzo hxy' h'

/-- No rational number squares to $2$. -/
private theorem rat_sq_ne_two (q : ℚ) : q ^ 2 ≠ 2 := by
  intro hq
  have h : IsSquare (2 : ℚ) := ⟨q, by rw [← hq]; ring⟩
  rw [Rat.isSquare_iff] at h
  obtain ⟨⟨r, hr⟩, -⟩ := h
  have hr' : r * r = 2 := by simpa using hr.symm
  have h1 : -2 < r := by nlinarith
  have h2 : r < 2 := by nlinarith
  interval_cases r <;> omega

end FermatQuarticDifference

open FermatQuarticDifference

/-- **Fermat's theorem on $x^4 - y^4 = z^2$.** There are no positive integers $x$, $y$, $z$
with $x^4 - y^4 = z^2$.

Source: Keith Conrad, *Proofs by descent*, Theorem 3.10. -/
theorem Int.not_pow_four_sub_pow_four_eq_sq {x y z : ℤ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    x ^ 4 - y ^ 4 ≠ z ^ 2 := fun h => not_pos hx hy hz (by linear_combination -h)

/-- **Rational solutions of $x^4 - y^4 = z^2$.** If rational numbers $x$, $y$, $z$ satisfy
$x^4 - y^4 = z^2$, then $y = 0$ or $z = 0$.

Source: Keith Conrad, *Proofs by descent*, Corollary 3.14. -/
theorem Rat.eq_zero_or_eq_zero_of_pow_four_sub_pow_four_eq_sq {x y z : ℚ}
    (h : x ^ 4 - y ^ 4 = z ^ 2) : y = 0 ∨ z = 0 := by
  by_contra hyz
  push Not at hyz
  obtain ⟨hy, hz⟩ := hyz
  have hx : x ≠ 0 := by
    rintro rfl
    have : 0 < y ^ 4 + z ^ 2 := by positivity
    nlinarith
  -- Clear the denominators.
  set D : ℤ := (x.den : ℤ) * y.den * z.den with hD
  have hD0 : (0 : ℚ) < D := by rw [hD]; push_cast; positivity
  have hxD : x * D = (x.num * y.den * z.den : ℤ) := by
    rw [hD]; push_cast; rw [← Rat.mul_den_eq_num x]; ring
  have hyD : y * D = (y.num * x.den * z.den : ℤ) := by
    rw [hD]; push_cast; rw [← Rat.mul_den_eq_num y]; ring
  have hzD : z * D = (z.num * x.den * y.den : ℤ) := by
    rw [hD]; push_cast; rw [← Rat.mul_den_eq_num z]; ring
  set A : ℤ := x.num * y.den * z.den
  set B : ℤ := y.num * x.den * z.den
  set C : ℤ := z.num * x.den * y.den
  have hABC : A ^ 4 - B ^ 4 = (C * D) ^ 2 := by
    have : ((A : ℚ)) ^ 4 - (B : ℚ) ^ 4 = ((C : ℚ) * D) ^ 2 := by
      rw [← hxD, ← hyD, ← hzD]
      linear_combination (D : ℚ) ^ 4 * h
    exact_mod_cast this
  have hA : A ≠ 0 := by
    intro hA; rw [hA] at hxD; push_cast at hxD
    exact hx (by simpa [hD0.ne'] using hxD)
  have hB : B ≠ 0 := by
    intro hB; rw [hB] at hyD; push_cast at hyD
    exact hy (by simpa [hD0.ne'] using hyD)
  have hCD : C * D ≠ 0 := by
    intro hC
    have : z * D = 0 := by
      rw [hzD]
      have hD' : (D : ℚ) ≠ 0 := hD0.ne'
      have hDz : D ≠ 0 := by exact_mod_cast hD'
      have : C = 0 := by
        rcases mul_eq_zero.mp hC with h | h
        · exact h
        · exact absurd h hDz
      simp [this]
    exact hz (by simpa [hD0.ne'] using this)
  refine Int.not_pow_four_sub_pow_four_eq_sq (abs_pos.mpr hA) (abs_pos.mpr hB)
    (abs_pos.mpr hCD) ?_
  have h4 : ∀ t : ℤ, |t| ^ 4 = t ^ 4 := fun t => by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
  rw [h4, h4, sq_abs]
  exact hABC

/-- **No Pythagorean triple has two square terms.** If $a$, $b$, $c$ are positive integers with
$a^2 + b^2 = c^2$, then no two of $a$, $b$, $c$ are both perfect squares.

Source: Keith Conrad, *Proofs by descent*, Corollary 3.12. -/
theorem PythagoreanTriple.not_two_isSquare {a b c : ℤ} (h : PythagoreanTriple a b c)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ¬ (IsSquare a ∧ IsSquare b) ∧ ¬ (IsSquare a ∧ IsSquare c) ∧
      ¬ (IsSquare b ∧ IsSquare c) := by
  unfold PythagoreanTriple at h
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨r, rfl⟩, ⟨s, rfl⟩⟩
    refine not_fermat_42 (a := r) (b := s) (c := c) ?_ ?_ (by linear_combination h)
    · rintro rfl; simp at ha
    · rintro rfl; simp at hb
  · rintro ⟨⟨r, rfl⟩, ⟨s, rfl⟩⟩
    rcases Rat.eq_zero_or_eq_zero_of_pow_four_sub_pow_four_eq_sq
      (x := s) (y := r) (z := b) (by exact_mod_cast (by linear_combination -h :
        s ^ 4 - r ^ 4 = b ^ 2)) with h0 | h0
    · norm_cast at h0; subst h0; simp at ha
    · norm_cast at h0; omega
  · rintro ⟨⟨r, rfl⟩, ⟨s, rfl⟩⟩
    rcases Rat.eq_zero_or_eq_zero_of_pow_four_sub_pow_four_eq_sq
      (x := s) (y := r) (z := a) (by exact_mod_cast (by linear_combination -h :
        s ^ 4 - r ^ 4 = a ^ 2)) with h0 | h0
    · norm_cast at h0; subst h0; simp at hb
    · norm_cast at h0; omega

/-- **Triangular numbers that are fourth powers.** For a positive integer $m$, the sum
$1 + 2 + \dots + m$ is the fourth power of a natural number if and only if $m = 1$.

Source: Keith Conrad, *Proofs by descent*, Corollary 3.13. -/
theorem Nat.exists_sum_Icc_eq_pow_four_iff {m : ℕ} (hm : 0 < m) :
    (∃ n : ℕ, ∑ i ∈ Finset.Icc 1 m, i = n ^ 4) ↔ m = 1 := by
  refine ⟨fun ⟨n, h⟩ => ?_, fun h => ⟨1, by subst h; rfl⟩⟩
  have hgauss : ∀ k : ℕ, (∑ i ∈ Finset.Icc 1 k, i) * 2 = k * (k + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_Icc_succ_top (by omega), add_mul, ih]; ring
  have hmn : m * (m + 1) = 2 * n ^ 4 := by rw [← hgauss, h]; ring
  have hfour : ∀ a b : ℕ, Nat.Coprime a b → a * b = n ^ 4 → ∃ u : ℕ, a = u ^ 4 := by
    intro a b hab hprod
    exact exists_eq_pow_of_mul_eq_pow (by rw [Nat.isUnit_iff]; exact hab) hprod
  rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · -- `m = 2t = 2u⁴` and `m + 1 = v⁴`.
    have hprod : t * (2 * t + 1) = n ^ 4 := by nlinarith
    have hcop : Nat.Coprime t (2 * t + 1) :=
      (Nat.coprime_mul_right_add_right t 1 2).mpr (Nat.coprime_one_right t)
    obtain ⟨u, rfl⟩ := hfour _ _ hcop hprod
    obtain ⟨v, hv⟩ := hfour _ _ hcop.symm (by rw [mul_comm]; exact hprod)
    exfalso
    have hu : u ≠ 0 := by rintro rfl; simp at hm
    have hv0 : v ≠ 0 := by rintro rfl; simp at hv
    refine not_fermat_42 (a := (u : ℤ) ^ 2) (b := v) (c := (u : ℤ) ^ 4 + 1) (by positivity)
      (by exact_mod_cast hv0) ?_
    have hv' : (v : ℤ) ^ 4 = 2 * (u : ℤ) ^ 4 + 1 := by exact_mod_cast hv.symm
    linear_combination hv'
  · -- `m = 2t + 1 = u⁴` and `t + 1 = v⁴`.
    have hprod : (2 * t + 1) * (t + 1) = n ^ 4 := by nlinarith
    have hcop : Nat.Coprime (2 * t + 1) (t + 1) := by
      have h1 : Nat.Coprime t (t + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right t)
      have h2 : Nat.Coprime (t + 1) (t + (t + 1)) := Nat.coprime_add_self_right.mpr h1.symm
      rw [show 2 * t + 1 = t + (t + 1) by ring]
      exact h2.symm
    obtain ⟨u, hu⟩ := hfour _ _ hcop hprod
    obtain ⟨v, hv⟩ := hfour _ _ hcop.symm (by rw [mul_comm]; exact hprod)
    rcases Nat.lt_or_ge v 2 with hv2 | hv2
    · interval_cases v <;> omega
    · exfalso
      have hu0 : u ≠ 0 := by rintro rfl; simp at hu
      have hv' : (u : ℤ) ^ 4 + 1 = 2 * (v : ℤ) ^ 4 := by
        have : u ^ 4 + 1 = 2 * v ^ 4 := by omega
        exact_mod_cast this
      have hv2' : (2 : ℤ) ≤ v := by exact_mod_cast hv2
      have h16 : (16 : ℤ) ≤ (v : ℤ) ^ 4 := by
        have := pow_le_pow_left₀ (by norm_num) hv2' 4
        norm_num at this
        linarith
      refine Int.not_pow_four_sub_pow_four_eq_sq (x := (v : ℤ) ^ 2) (y := u)
        (z := (v : ℤ) ^ 4 - 1) (by positivity) (by positivity) (by linarith) ?_
      linear_combination -hv'

/-- **Rational points of $y^2 = x^3 - x$.** The rational solutions of $y^2 = x^3 - x$ are
exactly $(0, 0)$, $(1, 0)$ and $(-1, 0)$.

Source: Keith Conrad, *Proofs by descent*, Corollary 3.19. -/
theorem Rat.sq_eq_pow_three_sub_self_iff {x y : ℚ} :
    y ^ 2 = x ^ 3 - x ↔ y = 0 ∧ (x = 0 ∨ x = 1 ∨ x = -1) := by
  constructor
  · intro h
    have hy : y = 0 := by
      by_contra hy
      have key : (x ^ 2 + 1) ^ 4 - (2 * y) ^ 4 =
          ((x ^ 2 - 2 * x - 1) * (x ^ 2 + 2 * x - 1)) ^ 2 := by
        linear_combination (-16 * (y ^ 2 + x ^ 3 - x)) * h
      rcases Rat.eq_zero_or_eq_zero_of_pow_four_sub_pow_four_eq_sq key with h0 | h0
      · exact hy (by linarith)
      · rcases mul_eq_zero.mp h0 with h1 | h1
        · exact rat_sq_ne_two (x - 1) (by linear_combination h1)
        · exact rat_sq_ne_two (x + 1) (by linear_combination h1)
    refine ⟨hy, ?_⟩
    subst hy
    have : x * ((x - 1) * (x + 1)) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp this with h1 | h1
    · exact Or.inl h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (by linarith))
  · rintro ⟨rfl, hx | hx | hx⟩ <;> subst hx <;> norm_num

/-- **$1$ is not a congruent number (Fermat).** There are no positive rational numbers $a$, $b$,
$c$ with $a^2 + b^2 = c^2$ and $\frac{1}{2} a b = 1$: no right triangle with rational sides has
area $1$.

Source: Keith Conrad, *The congruent number problem*, Definition 1.1 and Theorem 2.1. -/
theorem Rat.not_exists_right_triangle_area_one :
    ¬ ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b / 2 = 1 := by
  rintro ⟨a, b, c, ha, hb, hc, h1, h2⟩
  have hab : a * b = 2 := by linarith
  have key : c ^ 4 - 2 ^ 4 = (a ^ 2 - b ^ 2) ^ 2 := by
    linear_combination (-(c ^ 2 + a ^ 2 + b ^ 2)) * h1 + (4 * (a * b + 2)) * hab
  rcases Rat.eq_zero_or_eq_zero_of_pow_four_sub_pow_four_eq_sq key with h0 | h0
  · norm_num at h0
  · have hab' : a = b := by
      have : (a - b) * (a + b) = 0 := by linear_combination h0
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · linarith
    subst hab'
    exact rat_sq_ne_two a (by linear_combination hab)
