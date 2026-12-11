/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.RingHoms
import MathlibExt.NumberTheory.Padics.HilbertSymbol.TwoFormula
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.Padics.Hensel

/-!
# Sums of two squares in the $p$-adic integers

This file describes which $p$-adic integers are sums of two squares of $p$-adic integers.

## Main results

* `PadicInt.exists_sq_add_sq_of_mod_four_eq_one`: for a prime $p \equiv 1 \pmod 4$, every
  $t \in \mathbb{Z}_p$ is a sum of two squares in $\mathbb{Z}_p$.
* `PadicInt.exists_sq_add_sq_iff_even_valuation`: for a prime $p \equiv 3 \pmod 4$, a nonzero
  $t \in \mathbb{Z}_p$ is a sum of two squares in $\mathbb{Z}_p$ if and only if $v_p(t)$ is even.
* `PadicInt.exists_sq_add_sq_two_pow_mul_iff`: for $e \ge 0$ and a unit $u$ of $\mathbb{Z}_2$,
  $2^e u$ is a sum of two squares in $\mathbb{Z}_2$ if and only if $u \equiv 1 \pmod 4$.

The proofs follow Conrad: Hensel's lemma lifts a square root of $-1$, or a representation of a
unit as a sum of two squares modulo $p$, from $\mathbb{Z}/p$ to $\mathbb{Z}_p$, and the
$2$-adic case uses the description of the unit squares of $\mathbb{Z}_2$ modulo $8$. The two
"only if" directions are proved by descent on the valuation (dividing both summands by $p$, or by
$2$) instead of Conrad's computation in $\mathbb{Q}_p$.

## References

* K. Conrad, *The local-global principle*, expository note,
  https://kconrad.math.uconn.edu/blurbs/gradnumthy/localglobal.pdf (version of 5 February 2024),
  Theorems 2.3 and 2.4 (p. 2) and Theorem 2.5 (p. 3).
-/

public section

namespace PadicInt

variable {p : ℕ} [hp : Fact p.Prime]

private theorem toZMod_eq_zero_iff_dvd (x : ℤ_[p]) : toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker, ker_toZMod, maximalIdeal_eq_span_p, Ideal.mem_span_singleton]

private theorem norm_eq_one_of_toZMod_ne_zero {x : ℤ_[p]} (hx : toZMod x ≠ 0) : ‖x‖ = 1 := by
  refine le_antisymm (norm_le_one x) (not_lt.mp fun h => hx ?_)
  rw [toZMod_eq_zero_iff_dvd, ← norm_lt_one_iff_dvd]
  exact h

private theorem two_ne_zero_zmod (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h')

private theorem toZMod_natCast_val (s : ZMod p) : toZMod ((s.val : ℕ) : ℤ_[p]) = s := by
  rw [map_natCast, ZMod.natCast_zmod_val]

/-- Hensel's lemma for square roots at an odd prime: if `a ^ 2 ≡ c (mod p)` with `a` a unit,
then `c` is a square. -/
private theorem exists_sq_eq_of_toZMod (hp2 : p ≠ 2) {a c : ℤ_[p]} (ha : toZMod a ≠ 0)
    (h : toZMod (a ^ 2 - c) = 0) : ∃ z : ℤ_[p], z ^ 2 = c := by
  open Polynomial in
  have h_eval : aeval a (X ^ 2 - C c) = a ^ 2 - c := by simp [aeval_def]
  open Polynomial in
  have h_der : aeval a (derivative (X ^ 2 - C c)) = 2 * a := by
    simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, map_mul,
      Nat.cast_ofNat, aeval_X, Nat.add_one_sub_one, pow_one, aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply]
  have h2a : ‖(2 : ℤ_[p]) * a‖ = 1 := by
    refine norm_eq_one_of_toZMod_ne_zero ?_
    rw [map_mul, map_ofNat]
    exact mul_ne_zero (two_ne_zero_zmod hp2) ha
  have hlt : ‖a ^ 2 - c‖ < 1 := by
    rw [norm_lt_one_iff_dvd, ← toZMod_eq_zero_iff_dvd]
    exact h
  open Polynomial in
  have hhyp : ‖aeval a (X ^ 2 - C c)‖ < ‖aeval a (derivative (X ^ 2 - C c))‖ ^ 2 := by
    rw [h_eval, h_der, h2a, one_pow]
    exact hlt
  obtain ⟨z, hz, -⟩ := hensels_lemma hhyp
  refine ⟨z, ?_⟩
  simp [aeval_def] at hz
  linear_combination hz

/-- **Sums of two squares in $\mathbb{Z}_p$ for $p \equiv 1 \pmod 4$.** Let $p$ be a prime with
$p \equiv 1 \pmod 4$. Then every $p$-adic integer $t$ is a sum $x^2 + y^2$ of two squares of
$p$-adic integers.

Source: K. Conrad, *The local-global principle*, Theorem 2.3, p. 2. -/
theorem exists_sq_add_sq_of_mod_four_eq_one (hp4 : p % 4 = 1) (t : ℤ_[p]) :
    ∃ x y : ℤ_[p], x ^ 2 + y ^ 2 = t := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp4
  -- A square root of `-1` modulo `p` lifts to `ℤ_[p]`.
  obtain ⟨s₀, hs₀⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega : p % 4 ≠ 3)
  have hs₀0 : s₀ ≠ 0 := by
    rintro rfl
    simp at hs₀
  obtain ⟨s, hs⟩ := exists_sq_eq_of_toZMod (c := -1) hp2
    (by rw [toZMod_natCast_val]; exact hs₀0)
    (by rw [map_sub, map_pow, toZMod_natCast_val, map_neg, map_one, hs₀]; ring)
  -- `2` is a unit of `ℤ_[p]`.
  obtain ⟨i, hi⟩ : ∃ i : ℤ_[p], 2 * i = 1 := by
    have h2 : IsUnit (2 : ℤ_[p]) := by
      rw [isUnit_iff]
      refine norm_eq_one_of_toZMod_ne_zero ?_
      rw [map_ofNat]
      exact two_ne_zero_zmod hp2
    obtain ⟨i, hi⟩ := h2.exists_right_inv
    exact ⟨i, hi⟩
  -- `t = ((1 + t)/2)^2 + (s (t - 1)/2)^2`.
  refine ⟨(1 + t) * i, s * (t - 1) * i, ?_⟩
  linear_combination (i ^ 2 * (t - 1) ^ 2) * hs + (t * (2 * i + 1)) * hi

/-- At an odd prime, a $p$-adic integer that is a unit modulo $p$ is a sum of two squares
(Conrad, Theorem 2.4, Step 1). -/
private theorem exists_sq_add_sq_of_toZMod_ne_zero (hp2 : p ≠ 2) {u : ℤ_[p]}
    (hu : toZMod u ≠ 0) : ∃ x y : ℤ_[p], x ^ 2 + y ^ 2 = u := by
  obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq p (toZMod u)
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      rintro rfl
      exact hu (by rw [← hab, ha]; ring)
    obtain ⟨y, hy⟩ := exists_sq_eq_of_toZMod (a := ((b.val : ℕ) : ℤ_[p]))
      (c := u - ((a.val : ℕ) : ℤ_[p]) ^ 2) hp2 (by rw [toZMod_natCast_val]; exact hb)
      (by rw [map_sub, map_sub, map_pow, map_pow, toZMod_natCast_val, toZMod_natCast_val,
        ← hab]; ring)
    exact ⟨(a.val : ℤ_[p]), y, by rw [hy]; ring⟩
  · obtain ⟨x, hx⟩ := exists_sq_eq_of_toZMod (a := ((a.val : ℕ) : ℤ_[p]))
      (c := u - ((b.val : ℕ) : ℤ_[p]) ^ 2) hp2 (by rw [toZMod_natCast_val]; exact ha)
      (by rw [map_sub, map_sub, map_pow, map_pow, toZMod_natCast_val, toZMod_natCast_val,
        ← hab]; ring)
    exact ⟨x, (b.val : ℤ_[p]), by rw [hx]; ring⟩

/-- For $p \equiv 3 \pmod 4$, if $p \mid x^2 + y^2$ then $p \mid x$ and $p \mid y$, since $-1$ is
not a square modulo $p$. -/
private theorem dvd_and_dvd_of_dvd_sq_add_sq (hp4 : p % 4 = 3) {x y : ℤ_[p]}
    (h : (p : ℤ_[p]) ∣ x ^ 2 + y ^ 2) : (p : ℤ_[p]) ∣ x ∧ (p : ℤ_[p]) ∣ y := by
  have hnsq : ¬ IsSquare (-1 : ZMod p) := fun hsq =>
    ZMod.exists_sq_eq_neg_one_iff.mp hsq hp4
  rw [← toZMod_eq_zero_iff_dvd, map_add, map_pow, map_pow] at h
  rw [← toZMod_eq_zero_iff_dvd, ← toZMod_eq_zero_iff_dvd]
  by_contra hne
  rcases not_and_or.mp hne with hx | hy
  · exact hnsq ⟨toZMod y * (toZMod x)⁻¹, by field_simp; linear_combination -h⟩
  · exact hnsq ⟨toZMod x * (toZMod y)⁻¹, by field_simp; linear_combination -h⟩

/-- For $p \equiv 3 \pmod 4$, a nonzero sum of two squares in $\mathbb{Z}_p$ has even valuation
(the descent replacing Conrad, Theorem 2.4, Step 3). -/
private theorem not_valuation_eq_two_mul_add_one (hp4 : p % 4 = 3) (n : ℕ) :
    ∀ x y : ℤ_[p], x ^ 2 + y ^ 2 ≠ 0 → (x ^ 2 + y ^ 2).valuation ≠ 2 * n + 1 := by
  induction n with
  | zero | succ n ih =>
    intro x y hne hv
    have hdvd : (p : ℤ_[p]) ∣ x ^ 2 + y ^ 2 := by
      have := (mem_span_pow_iff_le_valuation _ hne 1).mpr (by omega)
      rwa [pow_one, Ideal.mem_span_singleton] at this
    obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩⟩ := dvd_and_dvd_of_dvd_sq_add_sq hp4 hdvd
    have hsum : ((p : ℤ_[p]) * x') ^ 2 + ((p : ℤ_[p]) * y') ^ 2 =
        (p : ℤ_[p]) ^ 2 * (x' ^ 2 + y' ^ 2) := by ring
    have hne' : x' ^ 2 + y' ^ 2 ≠ 0 := fun h0 => hne (by rw [hsum, h0, mul_zero])
    rw [hsum, valuation_p_pow_mul _ _ hne'] at hv
    first
    | omega
    | exact ih x' y' hne' (by omega)

/-- **Sums of two squares in $\mathbb{Z}_p$ for $p \equiv 3 \pmod 4$.** Let $p$ be a prime with
$p \equiv 3 \pmod 4$ and let $t$ be a nonzero $p$-adic integer. Then $t$ is a sum $x^2 + y^2$ of
two squares of $p$-adic integers if and only if its $p$-adic valuation $v_p(t)$ is even.

Source: K. Conrad, *The local-global principle*, Theorem 2.4, p. 2. -/
theorem exists_sq_add_sq_iff_even_valuation (hp4 : p % 4 = 3) {t : ℤ_[p]} (ht : t ≠ 0) :
    (∃ x y : ℤ_[p], x ^ 2 + y ^ 2 = t) ↔ Even t.valuation := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp4
  constructor
  · rintro ⟨x, y, rfl⟩
    by_contra hodd
    obtain ⟨n, hn⟩ := Nat.not_even_iff_odd.mp hodd
    exact not_valuation_eq_two_mul_add_one hp4 n x y ht hn
  · rintro ⟨k, hk⟩
    set u := unitCoeff ht
    have hu : toZMod (u : ℤ_[p]) ≠ 0 := by
      intro h0
      have h1 := norm_units u
      rw [toZMod_eq_zero_iff_dvd, ← norm_lt_one_iff_dvd] at h0
      exact (lt_irrefl _ (h1 ▸ h0))
    obtain ⟨x, y, hxy⟩ := exists_sq_add_sq_of_toZMod_ne_zero hp2 hu
    refine ⟨x * (p : ℤ_[p]) ^ k, y * (p : ℤ_[p]) ^ k, ?_⟩
    conv_rhs => rw [unitCoeff_spec ht, hk, ← hxy]
    ring

/-- The residue of a `2`-adic integer modulo `4` is the image of its residue modulo `8`. -/
private theorem toZModPow_two_eq_cast (x : ℤ_[2]) :
    toZModPow 2 x = ZMod.cast (toZModPow 3 x) :=
  (cast_toZModPow 2 3 (by norm_num) x).symm

private theorem two_dvd_of_cast_eq_zero {x : ℤ_[2]}
    (hx : (ZMod.cast (toZModPow 3 x) : ZMod (2 ^ 1)) = 0) :
    (2 : ℤ_[2]) ∣ x := by
  rw [cast_toZModPow 1 3 (by norm_num), ← RingHom.mem_ker, ker_toZModPow,
    Ideal.mem_span_singleton] at hx
  simpa using hx

private theorem mod_eight_aux₀ : ∀ X Y U V : ZMod (2 ^ 3), U * V = 1 → X ^ 2 + Y ^ 2 = U →
    (ZMod.cast U : ZMod (2 ^ 2)) = 1 := by
  decide

private theorem mod_eight_aux₁ : ∀ X Y U V : ZMod (2 ^ 3), U * V = 1 →
    X ^ 2 + Y ^ 2 = 2 * U → (ZMod.cast U : ZMod (2 ^ 2)) = 1 := by
  decide

private theorem mod_eight_aux₂ : ∀ X Y W : ZMod (2 ^ 3), X ^ 2 + Y ^ 2 = 4 * W →
    (ZMod.cast X : ZMod (2 ^ 1)) = 0 ∧ (ZMod.cast Y : ZMod (2 ^ 1)) = 0 := by
  decide

private theorem mod_eight_aux₃ : ∀ U : ZMod (2 ^ 3), (ZMod.cast U : ZMod (2 ^ 2)) = 1 →
    U = 1 ∨ U = 5 := by
  decide

/-- If $x^2 + y^2 = 2^e u$ with $u$ a unit of $\mathbb{Z}_2$, then $u \equiv 1 \pmod 4$: by
descent on $e$, reading the equation modulo $8$. -/
private theorem toZModPow_two_eq_one_of_sq_add_sq (e : ℕ) :
    ∀ (u : ℤ_[2]ˣ) (x y : ℤ_[2]), x ^ 2 + y ^ 2 = 2 ^ e * u → toZModPow 2 (u : ℤ_[2]) = 1 := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    intro u x y hxy
    have hU : toZModPow 3 (u : ℤ_[2]) * toZModPow 3 ((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have h8 := congrArg (toZModPow 3) hxy
    simp only [map_add, map_pow, map_mul, map_ofNat] at h8
    rw [toZModPow_two_eq_cast]
    rcases e with _ | _ | e
    · exact mod_eight_aux₀ _ _ _ _ hU (by simpa using h8)
    · exact mod_eight_aux₁ _ _ _ _ hU (by simpa using h8)
    · have h8' : toZModPow 3 x ^ 2 + toZModPow 3 y ^ 2 =
          4 * (2 ^ e * toZModPow 3 (u : ℤ_[2])) := by
        rw [h8]; ring
      obtain ⟨hx, hy⟩ := mod_eight_aux₂ _ _ _ h8'
      obtain ⟨x', rfl⟩ := two_dvd_of_cast_eq_zero hx
      obtain ⟨y', rfl⟩ := two_dvd_of_cast_eq_zero hy
      have h4 : (4 : ℤ_[2]) * (x' ^ 2 + y' ^ 2) = 4 * (2 ^ e * u) := by
        linear_combination hxy
      rw [← toZModPow_two_eq_cast]
      exact ih e (by omega) u x' y' (mul_left_cancel₀ (by norm_num) h4)

/-- A unit of $\mathbb{Z}_2$ congruent to $1$ modulo $4$ is a sum of two squares (Conrad,
Theorem 2.5, Case 1). -/
private theorem exists_sq_add_sq_of_toZModPow_two_eq_one (u : ℤ_[2]ˣ)
    (h : toZModPow 2 (u : ℤ_[2]) = 1) : ∃ x y : ℤ_[2], x ^ 2 + y ^ 2 = u := by
  rw [toZModPow_two_eq_cast] at h
  rcases mod_eight_aux₃ _ h with h1 | h5
  · obtain ⟨s, hs⟩ := isSquare_of_toZModPow_three_eq_one h1
    exact ⟨s, 0, by rw [hs]; ring⟩
  · -- `u ≡ 5 (mod 8)`: `u / 5 ≡ 1 (mod 8)` is a square `s ^ 2`, and `u = s ^ 2 + (2 s) ^ 2`.
    obtain ⟨i, hi⟩ : ∃ i : ℤ_[2], 5 * i = 1 := by
      have h5u : IsUnit (5 : ℤ_[2]) := by
        rw [isUnit_iff]
        refine norm_eq_one_of_toZMod_ne_zero ?_
        rw [map_ofNat]
        decide
      obtain ⟨i, hi⟩ := h5u.exists_right_inv
      exact ⟨i, hi⟩
    have hw : toZModPow 3 ((u : ℤ_[2]) * i) = 1 := by
      have hi8 := congrArg (toZModPow 3) hi
      rw [map_mul, map_ofNat, map_one] at hi8
      rw [map_mul, h5, hi8]
    obtain ⟨s, hs⟩ := isSquare_of_toZModPow_three_eq_one hw
    refine ⟨s, 2 * s, ?_⟩
    linear_combination (-5 : ℤ_[2]) * hs + (u : ℤ_[2]) * hi

/-- **Sums of two squares in $\mathbb{Z}_2$.** Let $e \ge 0$ and let $u$ be a unit of
$\mathbb{Z}_2$. Then $2^e u$ is a sum $x^2 + y^2$ of two squares of $2$-adic integers if and only
if $u \equiv 1 \pmod 4$, that is, if the image of $u$ in $\mathbb{Z}/4$ is $1$.

Source: K. Conrad, *The local-global principle*, Theorem 2.5, p. 3. -/
theorem exists_sq_add_sq_two_pow_mul_iff (e : ℕ) (u : ℤ_[2]ˣ) :
    (∃ x y : ℤ_[2], x ^ 2 + y ^ 2 = 2 ^ e * u) ↔ toZModPow 2 (u : ℤ_[2]) = 1 := by
  refine ⟨fun ⟨x, y, h⟩ => toZModPow_two_eq_one_of_sq_add_sq e u x y h, fun h => ?_⟩
  induction e with
  | zero => simpa using exists_sq_add_sq_of_toZModPow_two_eq_one u h
  | succ e ih =>
    obtain ⟨x, y, hxy⟩ := ih
    exact ⟨x + y, x - y, by rw [pow_succ]; linear_combination 2 * hxy⟩

end PadicInt
