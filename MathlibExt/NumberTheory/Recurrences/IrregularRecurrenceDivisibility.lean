/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination

/-!
# Divisibility in irregular second-order recurrences

Let `w` be an integer sequence satisfying `w (n + 2) = a * w (n + 1) + b * w n`
for every natural number `n`. If `p` is prime, `p` does not divide `b`, and the initial
pair determinant vanishes modulo `p`, then either every term is divisible by `p` or none is.
Over `ZMod p`, vanishing of the determinant lets us propagate the relation
`w 0 * w (n + 1) = w 1 * w n` using the recurrence.
For odd prime $p$ with $p\nmid b$ and at least one of $w_0,w_1$ nonzero modulo $p$, if
$a^2+4b$ is a quadratic non-residue modulo $p$ (Legendre symbol $-1$), then the initial pair
determinant is nonzero modulo $p$, that is, `w` is `p`-regular.

## References

* Lawrence Somer and Michal Křížek, *Generalization of a Theorem of Vélez on Uniform
  Distribution in Second-Order Linear Recurrences*, INTEGERS 25 (2025), Article A1,
  pp. 1–9, Section 2 and Lemma 2.2 (ii) and (vi) (pp. 4–5).
  https://doi.org/10.5281/zenodo.14679256, https://math.colgate.edu/~integers/z1/z1.pdf
* W. Carlip and L. Somer, *Bounds for frequencies of residues of regular second-order
  recurrences modulo pʳ*, in *Number Theory in Progress*, Vol. 2, de Gruyter (1999),
  pp. 691–719, p. 695, supplies the case analysis cited by Somer and Křížek. The proof
  here uses the recurrence directly instead.
-/

namespace MetaMathlibExt

@[expose] public section

/-- `w` is regular modulo `p` (`p`-regular): `w₀ w₂ - w₁² ≢ 0 (mod p)`.

Source: Somer and Křížek, *Generalization of a Theorem of Vélez on
Uniform Distribution in Second-Order Linear Recurrences*, INTEGERS
25 (2025), Article A1, Section 2. -/
public def IsRegularMod (w : ℕ → ℤ) (p : ℕ) : Prop :=
  ¬ (p : ℤ) ∣ w 0 * w 2 - w 1 ^ 2

/-- **Irregularity in `ZMod`.** A sequence is not regular modulo `p` exactly when its initial
pair determinant vanishes in `ZMod p`. -/
public theorem not_isRegularMod_iff_cast_det_eq_zero {w : ℕ → ℤ} {p : ℕ} :
    ¬ IsRegularMod w p ↔ (w 0 : ZMod p) * (w 2 : ZMod p) - (w 1 : ZMod p) ^ 2 = 0 := by
  rw [IsRegularMod, not_not, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub,
    Int.cast_mul, Int.cast_pow]

/-- **Lemma 2.2 (vi).** Let `p` be prime, let `a, b` be integers, and let the integer sequence
`w` satisfy `w (n + 2) = a * w (n + 1) + b * w n` for every natural `n`. If `p ∤ b` and `w` is
irregular modulo `p`, then `p` divides every term of `w` or divides none of them.

Source: Somer and Křížek, *Generalization of a Theorem of Vélez on
Uniform Distribution in Second-Order Linear Recurrences*, INTEGERS
25 (2025), Article A1, Lemma 2.2 (vi) (`integers-2025-A1-lem-2-2`). -/
public theorem dvd_all_or_not_dvd_all_of_not_isRegularMod
    {a b : ℤ} {w : ℕ → ℤ} (hw : ∀ n : ℕ, w (n + 2) = a * w (n + 1) + b * w n) {p : ℕ} [Fact p.Prime]
        (hb : ¬ (p : ℤ) ∣ b) (hirr : ¬ IsRegularMod w p) :
    (∀ n : ℕ, (p : ℤ) ∣ w n) ∨ ∀ n : ℕ, ¬ (p : ℤ) ∣ w n := by
  let u (n : ℕ) : ZMod p := w n
  have hrec (n : ℕ) : u (n + 2) = (a : ZMod p) * u (n + 1) + (b : ZMod p) * u n := by
    simpa only [u, Int.cast_add, Int.cast_mul] using
      congrArg (fun z : ℤ => (z : ZMod p)) (hw n)
  have hinit : u 0 * u 2 = u 1 ^ 2 := sub_eq_zero.mp (not_isRegularMod_iff_cast_det_eq_zero.mp hirr)
  have hdiv (n : ℕ) : u n = 0 ↔ (p : ℤ) ∣ w n := ZMod.intCast_zmod_eq_zero_iff_dvd (w n) p
  by_cases hu0 : u 0 = 0
  · have hu1 : u 1 = 0 := by
      by_contra h
      exact pow_ne_zero 2 h (by simpa only [hu0, zero_mul] using hinit.symm)
    refine Or.inl fun n => (hdiv n).mp ?_
    induction n using Nat.twoStepInduction with
    | zero => exact hu0
    | one => exact hu1
    | more n hn hn1 => simp [hrec n, hn, hn1]
  · have hb' : (b : ZMod p) ≠ 0 := fun h => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp h)
    have hu1 : u 1 ≠ 0 := by
      intro h
      exact mul_ne_zero hu0 (mul_ne_zero hb' hu0) (by simpa [hrec 0, h] using hinit)
    have hshift (n : ℕ) : u 0 * u (n + 1) = u 1 * u n := by
      induction n using Nat.twoStepInduction with
      | zero => exact mul_comm (u 0) (u 1)
      | one => simpa only [pow_two] using hinit
      | more n hn hn1 =>
        linear_combination (a : ZMod p) * hn1 + (b : ZMod p) * hn +
          u 0 * hrec (n + 1) - u 1 * hrec n
    refine Or.inr fun n => mt (hdiv n).mpr ?_
    induction n with
    | zero => exact hu0
    | succ n ih =>
      intro hn
      exact mul_ne_zero hu1 ih (by simpa only [hn, mul_zero] using (hshift n).symm)

/-- **Lemma 2.2 (ii).** If `p` is an odd prime, `p ∤ b`, `p ∤ gcd(w₀, w₁)`, and `(D/p) = -1`, then
`w` is `p`-regular. Here `w_{n+2} = a w_{n+1} + b w_n` and `D = a² + 4b`.

Source: Somer and Křížek, *Generalization of a Theorem of Vélez on
Uniform Distribution in Second-Order Linear Recurrences*, INTEGERS
25 (2025), Article A1, Lemma 2.2 (ii) (`integers-2025-A1-lem-2-2`). -/
public theorem isRegularMod_of_legendreSym_eq_neg_one
    {a b : ℤ} {w : ℕ → ℤ} (hw : ∀ n : ℕ, w (n + 2) = a * w (n + 1) + b * w n) {p : ℕ} [Fact p.Prime]
        (hp2 : p ≠ 2) (hb : ¬ (p : ℤ) ∣ b)
    (hw01 : ¬ ((p : ℤ) ∣ w 0 ∧ (p : ℤ) ∣ w 1)) (hD : legendreSym p (a ^ 2 + 4 * b) = -1) :
    IsRegularMod w p := by
  by_contra hirr
  let u₀ : ZMod p := w 0
  let u₁ : ZMod p := w 1
  have hdet : u₀ * (w 2 : ZMod p) - u₁ ^ 2 = 0 :=
    not_isRegularMod_iff_cast_det_eq_zero.mp hirr
  have hnondiv := (dvd_all_or_not_dvd_all_of_not_isRegularMod hw hb hirr).resolve_left
    (fun h => hw01 ⟨h 0, h 1⟩)
  have hnz : u₀ ≠ 0 := fun h => hnondiv 0 ((ZMod.intCast_zmod_eq_zero_iff_dvd (w 0) p).mp h)
  have hrec : (w 2 : ZMod p) = (a : ZMod p) * u₁ + (b : ZMod p) * u₀ := by
    simpa only [u₀, u₁, zero_add, Int.cast_add, Int.cast_mul] using
      congrArg (fun z : ℤ => (z : ZMod p)) (hw 0)
  let t := u₁ / u₀
  have ht : t * u₀ = u₁ := div_mul_cancel₀ _ hnz
  rw [hrec, ← ht] at hdet
  have hquad : t ^ 2 - (a : ZMod p) * t - (b : ZMod p) = 0 := by
    have h : (t ^ 2 - (a : ZMod p) * t - (b : ZMod p)) * u₀ ^ 2 = 0 := by
      linear_combination -hdet
    exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero 2 hnz)
  have hsq : (2 * t - (a : ZMod p)) ^ 2 = ((a ^ 2 + 4 * b : ℤ) : ZMod p) := by
    push_cast
    linear_combination 4 * hquad
  have hcard := legendreSym.card_sqrts p hp2 (a ^ 2 + 4 * b)
  rw [hD] at hcard
  have hpos : 0 <
      ({x : ZMod p | x ^ 2 = ((a ^ 2 + 4 * b : ℤ) : ZMod p)} : Set (ZMod p)).toFinset.card :=
    Finset.card_pos.mpr ⟨_, Set.mem_toFinset.mpr hsq⟩
  omega

end

end MetaMathlibExt
