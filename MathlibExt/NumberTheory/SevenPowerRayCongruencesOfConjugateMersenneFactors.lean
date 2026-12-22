/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Defs
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic

/-!
# Ray congruence depths of the Mersenne factors in the real quadratic ring
-/

namespace MersenneRayFactors
private abbrev A :=
  Zsqrtd 2

private def nu (t : ℕ) : A :=
  ⟨2 * (8 : ℤ) ^ t - 1, 8 ^ t - 1⟩

private lemma norm (t : ℕ) : (nu t).norm = 2 ^ (6 * t + 1) - 1 := by
  change (2 * (8 : ℤ) ^ t - 1) * (2 * 8 ^ t - 1) - 2 * (8 ^ t - 1) * (8 ^ t - 1) = _
  rw [pow_succ, show 6 * t = 3 * t * 2 by omega, pow_mul, pow_mul]; norm_num; ring

private lemma emb (h : A →+* ℝ) (t : ℕ) : 0 < h (nu t) ∧ 0 < h (star (nu t)) := by
  let s : A := ⟨0, 1⟩
  have eq : s ^ 2 = 2 := by decide
  have v := congrArg h eq
  rw [map_pow, map_ofNat] at v
  have lo : -2 < h s := by nlinarith [sq_nonneg (h s + 1)]
  have hi : h s < 2 := by nlinarith [sq_nonneg (h s - 1)]
  let u : ℤ := 8 ^ t
  have rep (a b : ℤ) : (⟨a, b⟩ : A) = (a : A) + (b : A) * s := by
    change _ = (a : A) + (b : A) * (⟨0, 1⟩ : A); rw [Zsqrtd.smul_val]; apply Zsqrtd.ext
    · change a = a + b * 0; ring
    · change b = 0 + b * 1; ring
  have de := rep (2 * u - 1) (u - 1); have ds := rep (2 * u - 1) (-(u - 1))
  change nu t = _ at de; change star (nu t) = _ at ds
  have hu : (1 : ℝ) ≤ (u : ℝ) := by dsimp [u]; push_cast; exact one_le_pow₀ (by norm_num)
  rw [ds, de]
  simp only [map_add, map_sub, map_mul, map_intCast, Int.cast_sub, Int.cast_mul,
    Int.cast_ofNat, Int.cast_one, Int.cast_neg, map_ofNat, map_one, map_neg]
  constructor <;>
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 2 + h s by linarith),
      mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 2 - h s by linarith)]

private lemma scal (m : ℕ) (x : A) : (m : A) ∣ x ↔ (m : ℤ) ∣ x.re ∧ (m : ℤ) ∣ x.im := by
  constructor
  · rintro ⟨y, rfl⟩; constructor
    · exact ⟨y.re, by simp [Zsqrtd.re_mul]⟩
    · exact ⟨y.im, by simp [Zsqrtd.im_mul]⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact
      ⟨⟨a, b⟩,
        Zsqrtd.ext (by simpa [Zsqrtd.re_mul] using ha)
          (by simpa [Zsqrtd.im_mul] using hb)⟩

private lemma exactVal (t : ℕ) (ht : 0 < t) :
    padicValNat 7 (8 ^ t - 1) = 1 + padicValNat 7 t := by
  let instMersennePrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
  have e :=
    Nat.multiplicity_pow_sub_pow (p := 7) (x := 8) (y := 1) (by decide) (by decide)
      (by decide) (by decide) ht.ne'
  simp only [one_pow] at e; change multiplicity 7 (8 ^ t - 1) = multiplicity 7 7 + _ at e
  simpa only [Nat.padicValNat_def,
    multiplicity_self (Nat.finiteMultiplicity_iff.mpr (by decide : 7 ≠ 1 ∧ 0 < 7))] using
    e

private lemma divs (t j : ℕ) (ht : 0 < t) : 7 ^ (j + 1) ∣ 8 ^ t - 1 ↔ 7 ^ j ∣ t := by
  have pos : 1 < (8 : ℕ) ^ t := one_lt_pow₀ (by decide) ht.ne'
  have a := Nat.finiteMultiplicity_iff.mpr (show 7 ≠ 1 ∧ 0 < 8 ^ t - 1 by omega)
  have b := Nat.finiteMultiplicity_iff.mpr (show 7 ≠ 1 ∧ 0 < t by omega)
  rw [a.pow_dvd_iff_le_multiplicity, b.pow_dvd_iff_le_multiplicity, ← Nat.padicValNat_def,
    ← Nat.padicValNat_def, exactVal _ ht]
  omega

private lemma ray (t j : ℕ) (ht : 0 < t) :
    ((7 : A) ^ (j + 1) ∣ nu t - 1 ↔ 7 ^ j ∣ t) ∧
      ((7 : A) ^ (j + 1) ∣ star (nu t) - 1 ↔ 7 ^ j ∣ t) := by
  let u : ℤ := 8 ^ t - 1; let m := 7 ^ (j + 1)
  have key : (m : ℤ) ∣ u ↔ 7 ^ j ∣ t := by
    rw [← divs _ _ ht, ← Int.natCast_dvd_natCast]
    dsimp [u, m]; push_cast [Nat.one_le_pow _ _ (by decide : 0 < 8)]; rfl
  have v : ((m : A) ∣ nu t - 1) ↔ (m : ℤ) ∣ 2 * u ∧ (m : ℤ) ∣ u := by
    rw [scal]
    change (_ ∣ 2 * (8 : ℤ) ^ t - 1 - 1 ∧ _) ↔ _
    rw [show 2 * (8 : ℤ) ^ t - 1 - 1 = 2 * u by dsimp [u]; ring]; simp [nu, u]
  have w : ((m : A) ∣ star (nu t) - 1) ↔ (m : ℤ) ∣ 2 * u ∧ (m : ℤ) ∣ -u := by
    rw [scal]
    change (_ ∣ 2 * (8 : ℤ) ^ t - 1 - 1 ∧ _) ↔ _
    rw [show 2 * (8 : ℤ) ^ t - 1 - 1 = 2 * u by dsimp [u]; ring]; simp [nu, u]
  rw [show (7 : A) ^ (j + 1) = (m : A) by dsimp [m]; push_cast; rfl, v, w, ← key,
    dvd_neg]
  exact
    ⟨⟨And.right, fun h => ⟨dvd_mul_of_dvd_right h _, h⟩⟩,
      ⟨And.right, fun h => ⟨dvd_mul_of_dvd_right h _, h⟩⟩⟩

/-- **Exact ray depths for two Mersenne factors.**
For $t\ge1$, put $\ell=6t+1$, $u=8^t$ and
$\nu=(2u-1)+(u-1)\sqrt2$. The factors $\nu$ and its conjugate are
totally positive in $\mathbb Z[\sqrt2]$ and their product is $2^\ell-1$.
For $j\ge1$, either factor is $1$ modulo the ideal $(7^j)$ exactly when
$7^{j-1}$ divides $t$. Their exact congruence depth is $1+v_7(t)$, since
$v_7(8^t-1)=1+v_7(t)$. The least eligible exponent at depth at least $j$
is $6\cdot7^{j-1}+1$. Primality of the Mersenne number is not required.

Source: H. W. Lenstra, Jr. and P. Stevenhagen, [Artin reciprocity and Mersenne primes](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/2000a/art.pdf#page=11),
pp. 53–54. The authors give the factors and their congruence modulo seven.
The depth at every power of seven follows by lifting the exponent. -/
public theorem seven_power_ray_congruences_of_conjugate_mersenne_factors :
    let v (t : ℕ) : Zsqrtd 2 := ⟨2 * (8 : ℤ) ^ t - 1, 8 ^ t - 1⟩
    (∀ t : ℕ,
        0 < t →
          (v t).norm = 2 ^ (6 * t + 1) - 1 ∧
            v t * star (v t) = 2 ^ (6 * t + 1) - 1 ∧
              (∀ h : Zsqrtd 2 →+* ℝ, 0 < h (v t) ∧ 0 < h (star (v t))) ∧
                padicValNat 7 (8 ^ t - 1) = 1 + padicValNat 7 t ∧
                  ∀ j : ℕ,
                    ((7 : Zsqrtd 2) ^ (j + 1) ∣ v t - 1 ↔ 7 ^ j ∣ t) ∧
                      ((7 : Zsqrtd 2) ^ (j + 1) ∣ star (v t) - 1 ↔ 7 ^ j ∣ t)) ∧
      ∀ j : ℕ,
        IsLeast
          {l : ℕ | ∃ t : ℕ, 0 < t ∧ l = 6 * t + 1 ∧ (7 : Zsqrtd 2) ^ (j + 1) ∣ v t - 1}
          (6 * 7 ^ j + 1) := by
  intro _; constructor
  · intro t ht; refine ⟨norm t, ?_, fun h => emb h t, exactVal t ht, fun j => ray t j ht⟩
    change nu t * star (nu t) = _; rw [← Zsqrtd.norm_eq_mul_conj, norm]; push_cast; rfl
  · intro j; have pos : 0 < 7 ^ j := pow_pos (by decide) _
    refine ⟨⟨7 ^ j, pos, rfl, ((ray _ j pos).1).mpr dvd_rfl⟩, ?_⟩
    rintro l ⟨t, p, rfl, e⟩; have := Nat.le_of_dvd p ((ray t j p).1.mp e); omega


end MersenneRayFactors
