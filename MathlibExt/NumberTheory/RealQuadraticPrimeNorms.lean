/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Basic
import MathlibExt.NumberTheory.ThueLemma
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

/-!
# Primes represented by the real quadratic norm forms for two and three

## References

* P. L. Clark, [*Number Theory: A Contemporary Introduction*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf#page=56),
  April 2018 draft, Theorems 4.7 and 4.9, pp. 56–57.
-/

namespace Nat

-- A modular square root and Thue's lemma give a nonzero norm k·p, with −d < k < 1.
-- The upper bound is strict, so only negative multipliers need consideration.
private theorem small_norm {p d : ℕ} (hp : p.Prime) (hd : d.Prime) (hpd : d < p)
    (hs : IsSquare (d : ZMod p)) : ∃ x y k : ℤ,
    x ^ 2 - d * y ^ 2 = p * k ∧ -(d : ℤ) < k ∧ k < 1 ∧ k ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, hr⟩ := hs
  have h₀ : r ≠ 0 := by
    rintro rfl; rw [zero_mul] at hr
    exact (not_le_of_gt hpd) (Nat.le_of_dvd hd.pos ((ZMod.natCast_eq_zero_iff ..).mp hr))
  have hc : Int.gcd (r.val:ℤ) (p : ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast, Nat.gcd_comm]
    apply hp.coprime_iff_not_dvd.mpr
    intro h; exact h₀ (by rw [← ZMod.natCast_zmod_val r, ZMod.natCast_eq_zero_iff]; exact h)
  obtain ⟨x, y, hx, hX, hy, hY, he⟩ := MetaMathlibExt.thue_lemma_general r.val p
    (by exact_mod_cast hp.one_lt) hc
  have bound (z : ℤ) (hz : (|z|:ℝ) < Real.sqrt p) : z ^ 2 < (p : ℤ) := by
    have H := (sq_lt_sq₀ (abs_nonneg (z : ℝ)) (Real.sqrt_nonneg _)).mpr hz
    rw [sq_abs, Real.sq_sqrt (by positivity)] at H; exact_mod_cast H
  have Hx := bound x (by simpa using hX)
  have Hy := bound y (by simpa using hY)
  have con := (ZMod.intCast_eq_intCast_iff ..).mpr he
  push_cast at con; rw [ZMod.natCast_zmod_val] at con
  have hv : (p : ℤ) ∣ x ^ 2 - d * y ^ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by
    push_cast; rw [con, hr]; ring)
  obtain ⟨k, hk⟩ := hv
  have hpos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hdpos : (0 : ℤ) < d := by exact_mod_cast hd.pos
  refine ⟨x, y, k, hk, ?_, ?_, ?_⟩
  · by_contra! H; nlinarith [mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith : k + d ≤ 0),
      mul_pos hdpos (sub_pos.mpr Hy), sq_nonneg x]
  · by_contra! H; nlinarith [mul_nonneg hpos.le (by linarith : 0 ≤ k - 1),
      mul_nonneg hdpos.le (sq_nonneg y)]
  · rintro rfl; rw [mul_zero] at hk
    have hn : x^2 = (d:ℤ)*y^2 := by linarith
    have H : x.natAbs ^ 2 = d * y.natAbs ^ 2 := by
      simpa [Int.natAbs_pow, Int.natAbs_mul] using congrArg Int.natAbs hn
    have hyd : y.natAbs ≠ 0 := by intro e; simp_all
    have ee := congrArg (fun n : ℕ ↦ n.factorization d) H
    rw [Nat.factorization_pow, Nat.factorization_mul hd.ne_zero (pow_ne_zero _ hyd),
      Nat.factorization_pow, Finsupp.add_apply, hd.factorization_self] at ee
    simp only [Finsupp.smul_apply, smul_eq_mul] at ee; omega

private theorem residue_two (x y : ℤ) :
    (x ^ 2 - 2 * y ^ 2) % 8 = 1 ∨ (x ^ 2 - 2 * y ^ 2) % 8 = 7 ∨
    2 ∣ x ^ 2 - 2 * y ^ 2 := by
  have H : ∀ a b : ZMod 8,
      let z := a ^ 2 - 2 * b ^ 2; z.val = 1 ∨ z.val = 7 ∨ z.val % 2 = 0 := by
    decide +kernel
  have h := H x y
  change ((x : ZMod 8) ^ 2 - 2 * (y : ZMod 8) ^ 2).val = _ ∨ _ at h
  have he : ((x : ZMod 8) ^ 2 - 2 * (y : ZMod 8) ^ 2).val = ((x ^ 2 - 2 * y ^ 2) % 8).toNat := by
    have e := ZMod.val_intCast (n := 8) (x^2-2*y^2)
    push_cast at e; omega
  simp only [he] at h; omega

/-- **Clark's first bonus theorem.** A prime $p$ is represented over the integers by
$x^2-2y^2$ exactly when $p=2$ or $p\equiv1,7\pmod8$.

Source: P. L. Clark, [*Number Theory: A Contemporary Introduction*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf#page=56),
April 2018 draft, Theorem 4.7, p. 56. -/
public theorem prime_eq_sq_sub_two_sq_iff {p : ℕ} (hp : p.Prime) :
    (∃ x y : ℤ, x ^ 2 - 2 * y ^ 2 = p) ↔ p = 2 ∨ p % 8 = 1 ∨ p % 8 = 7 := by
  let : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro ⟨x, y, h⟩; have H := residue_two x y; rw [h] at H
    have := hp.eq_two_or_odd; omega
  · rintro (rfl | hc)
    · exact ⟨2, 1, rfl⟩
    · have h₀ : p ≠ 2 := by omega
      have hs := (ZMod.exists_sq_eq_two_iff (p := p) h₀).mpr hc
      obtain ⟨x, y, k, hk, h₁, h₂, h₃⟩ :=
        small_norm hp Nat.prime_two (by have := hp.two_le; omega) hs
      have he : k = -1 := by omega
      exact ⟨x + 2 * y, x + y, by rw [he] at hk; norm_num at hk; nlinarith only [hk]⟩


private theorem mod_twelve (x y : ℤ) :
    let r := (x ^ 2 - 3 * y ^ 2) % 12
    r = 0 ∨ r = 1 ∨ r = 4 ∨ r = 6 ∨ r = 9 ∨ r = 10 := by
  have H : ∀ a b : ZMod 12,
      let r := (a ^ 2 - 3 * b ^ 2).val; r = 0 ∨ r = 1 ∨ r = 4 ∨ r = 6 ∨ r = 9 ∨ r = 10 := by
    decide +kernel
  have he := ZMod.val_intCast (n := 12) (x ^ 2 - 3 * y ^ 2)
  push_cast at he
  have hr := H x y
  dsimp only at hr ⊢; omega

private theorem signed_three {p : ℕ} (hp : p.Prime) (hr : p % 12 = 1 ∨ p % 12 = 11) :
    ∃ x y : ℤ, x ^ 2 - 3 * y ^ 2 = p ∨ x ^ 2 - 3 * y ^ 2 = -(p : ℤ) := by
  let : Fact p.Prime := ⟨hp⟩
  have hp₃ : 3 < p := by have := hp.two_le; omega
  have H : IsSquare (3 : ZMod p) := by
    rcases hr with h | h
    · apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := p) (q := 3)
        (by omega) (by decide)).mpr
      have e : (p : ZMod 3) = 1 := (ZMod.natCast_eq_natCast_iff p 1 3).mpr (by
        change p % 3 = 1; omega)
      simp [e]
    · apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (p := p) (q := 3)
        (by omega) (by decide) (by omega)).mpr
      have e : (p : ZMod 3) = 2 := (ZMod.natCast_eq_natCast_iff p 2 3).mpr (by
        change p % 3 = 2; omega)
      rw [e]; decide
  obtain ⟨x, y, k, hk, h₁, h₂, h₃⟩ := small_norm hp Nat.prime_three hp₃ H
  norm_num at hk h₁
  have he : k = -1 ∨ k = -2 := by omega
  rcases he with rfl | rfl
  · exact ⟨x, y, Or.inr (by linarith)⟩
  · have ex := Int.sq_emod_two x
    have ey := Int.sq_emod_two y
    let a := (x + 3 * y) / 2
    let b := (x + y) / 2
    have ha : 2 * a = x + 3 * y := by dsimp [a]; omega
    have hb : 2 * b = x + y := by dsimp [b]; omega
    refine ⟨a, b, Or.inl ?_⟩
    nlinarith only [hk, congrArg (fun z : ℤ ↦ z ^ 2) ha, congrArg (fun z : ℤ ↦ z ^ 2) hb]

/-- **Clark's third bonus theorem.** A prime $p$ is represented by $x^2-3y^2$ over the integers
exactly for $p\equiv1\pmod{12}$. The opposite form $3y^2-x^2$ represents precisely $2$, $3$
and the primes $p\equiv11\pmod{12}$.

Source: P. L. Clark, [*Number Theory: A Contemporary Introduction*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf#page=57),
April 2018 draft, Theorem 4.9, p. 57. -/
public theorem prime_eq_signed_sq_sub_three_sq_iff {p : ℕ} (hp : p.Prime) :
    ((∃ x y : ℤ, x ^ 2 - 3 * y ^ 2 = p) ↔ p % 12 = 1) ∧
    ((∃ x y : ℤ, 3 * y ^ 2 - x ^ 2 = p) ↔ p = 2 ∨ p = 3 ∨ p % 12 = 11) := by
  have div₃ : 3 ∣ p → p = 3 := fun h ↦ ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  have odd := hp.eq_two_or_odd
  have pos (x y : ℤ) (h : x ^ 2 - 3 * y ^ 2 = p) : p % 12 = 1 := by
    have e := mod_twelve x y; dsimp only at e; rw [h] at e; omega
  have neg (x y : ℤ) (h : x ^ 2 - 3 * y ^ 2 = -(p : ℤ)) : p = 2 ∨ p = 3 ∨ p % 12 = 11 := by
    have e := mod_twelve x y; dsimp only at e; rw [h] at e; omega
  constructor
  · constructor
    · rintro ⟨x, y, h⟩; exact pos x y h
    · intro hr; obtain ⟨x, y, H | H⟩ := signed_three hp (Or.inl hr)
      · exact ⟨x, y, H⟩
      · have := neg x y H; omega
  · constructor
    · rintro ⟨x, y, h⟩; exact neg x y (by linarith)
    · rintro (rfl | rfl | hr)
      · exact ⟨1, 1, rfl⟩
      · exact ⟨0, 1, rfl⟩
      · obtain ⟨x, y, H | H⟩ := signed_three hp (Or.inr hr)
        · have := pos x y H; omega
        · exact ⟨x, y, by linarith⟩

end Nat
