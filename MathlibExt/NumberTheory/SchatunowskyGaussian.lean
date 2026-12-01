/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.SumTwoSquares

@[expose] public section

/-!
# Dalezman's Schatunowsky theorem for the Gaussian integers

Let `S` be the set of Gaussian integers `α` such that every Gaussian integer `β` coprime to `α`
with `1 < N β < N α` is a Gaussian prime. We show that `5 + 5i ∈ S`, that every element of `S`
has norm at most `50`, and that every element of `S` of norm `50` is an associate of `5 + 5i`.
The proof shows that an element of `S` is divisible by every Gaussian prime whose squared norm is
smaller than its norm, and compares the resulting divisibility with the primorial.
-/

namespace MetaMathlibExt

/-- The elements `α` of the Gaussian integers such that every `β` coprime to `α` with
`1 < N β < N α` is a Gaussian prime. -/
private def GHyp (α : GaussianInt) : Prop :=
  ∀ β : GaussianInt, 1 < β.norm → β.norm < α.norm → IsCoprime α β → Prime β

private lemma norm_ne_one_of_not_isUnit {z : GaussianInt} (h : ¬ IsUnit z) : z.norm ≠ 1 :=
  fun h1 => h ((Zsqrtd.norm_eq_one_iff' (by norm_num) z).1 h1)

private lemma isUnit_of_norm_eq_one {z : GaussianInt} (h : z.norm = 1) : IsUnit z :=
  (Zsqrtd.norm_eq_one_iff' (by norm_num) z).1 h

private lemma prime_of_norm_prime {π : GaussianInt} (h : Nat.Prime π.norm.natAbs) : Prime π := by
  refine irreducible_iff_prime.1 ⟨fun hu => h.one_lt.ne' (Zsqrtd.norm_eq_one_iff.2 hu),
    fun a b hab => ?_⟩
  have h1 : π.norm.natAbs = a.norm.natAbs * b.norm.natAbs := by
    rw [hab, Zsqrtd.norm_mul, Int.natAbs_mul]
  rcases (Nat.prime_mul_iff.1 (h1 ▸ h)) with ⟨_, hb⟩ | ⟨_, ha⟩
  · exact Or.inr (Zsqrtd.norm_eq_one_iff.1 hb)
  · exact Or.inl (Zsqrtd.norm_eq_one_iff.1 ha)

private lemma one_lt_norm_of_prime {π : GaussianInt} (h : Prime π) : 1 < π.norm := by
  have h0 : π.norm ≠ 0 := fun h0 => h.ne_zero (GaussianInt.norm_eq_zero.1 h0)
  have h1 : π.norm ≠ 1 := norm_ne_one_of_not_isUnit h.not_isUnit
  have := GaussianInt.norm_nonneg π
  omega

/-- If `α` has the Schatunowsky property, a Gaussian prime whose squared norm is below the norm of
`α` divides `α`. -/
private lemma dvd_of_sq_norm_lt {α π : GaussianInt} (hα : GHyp α) (hπ : Prime π)
    (h : π.norm ^ 2 < α.norm) : π ∣ α := by
  by_contra hd
  have hcop : IsCoprime α π :=
    ((Irreducible.coprime_iff_not_dvd hπ.irreducible).2 hd).symm
  have hn : (π ^ 2).norm = π.norm ^ 2 := by rw [pow_two, Zsqrtd.norm_mul, pow_two]
  have h1 := one_lt_norm_of_prime hπ
  have hp := hα (π ^ 2) (by rw [hn]; nlinarith) (by rw [hn]; exact h) (hcop.pow_right)
  have hirr := hp.irreducible
  rw [pow_two] at hirr
  rcases hirr.isUnit_or_isUnit rfl with hu | hu <;> exact hπ.not_isUnit hu

private lemma one_add_i_prime : Prime (⟨1, 1⟩ : GaussianInt) :=
  prime_of_norm_prime (by norm_num [Zsqrtd.norm_def]; exact Nat.prime_two)

private lemma norm_one_one : (⟨1, 1⟩ : GaussianInt).norm = 2 := by
  norm_num [Zsqrtd.norm_def]

private lemma dvd_two {α : GaussianInt} (hα : GHyp α) (h : 4 < α.norm) :
    (⟨1, 1⟩ : GaussianInt) ∣ α :=
  dvd_of_sq_norm_lt hα one_add_i_prime (by rw [norm_one_one]; omega)

private lemma norm_natCast' (q : ℕ) : (q : GaussianInt).norm = (q : ℤ) ^ 2 := by
  simp [Zsqrtd.norm_def]; ring

private lemma dvd_inert {α : GaussianInt} (hα : GHyp α) {q : ℕ} (hq : q.Prime) (h3 : q % 4 = 3)
    (hlt : (q : ℤ) ^ 4 < α.norm) : (q : GaussianInt) ∣ α := by
  have := Fact.mk hq
  refine dvd_of_sq_norm_lt hα (GaussianInt.prime_of_nat_prime_of_mod_four_eq_three q h3) ?_
  rw [norm_natCast']; ring_nf at hlt ⊢; exact hlt

private lemma dvd_split {α : GaussianInt} (hα : GHyp α) {q : ℕ} (hq : q.Prime) (h1 : q % 4 = 1)
    (hlt : (q : ℤ) ^ 2 < α.norm) : (q : GaussianInt) ∣ α := by
  have := Fact.mk hq
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := q) (by omega)
  have hab' : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = q := by exact_mod_cast hab
  have hq5 : 5 ≤ q := by have := hq.two_le; omega
  have hn1 : (⟨a, b⟩ : GaussianInt).norm = q := by
    rw [Zsqrtd.norm_def]; simp; nlinarith
  have hn2 : (⟨a, -b⟩ : GaussianInt).norm = q := by
    rw [Zsqrtd.norm_def]; simp; nlinarith
  have hp1 : Prime (⟨a, b⟩ : GaussianInt) := prime_of_norm_prime (by rw [hn1]; simpa using hq)
  have hp2 : Prime (⟨a, -b⟩ : GaussianInt) := prime_of_norm_prime (by rw [hn2]; simpa using hq)
  have hd1 : (⟨a, b⟩ : GaussianInt) ∣ α := by
    refine dvd_of_sq_norm_lt hα hp1 ?_
    rw [hn1]; exact hlt
  have hd2 : (⟨a, -b⟩ : GaussianInt) ∣ α := by
    refine dvd_of_sq_norm_lt hα hp2 ?_
    rw [hn2]; exact hlt
  have hndvd : ¬ (⟨a, b⟩ : GaussianInt) ∣ ⟨a, -b⟩ := by
    intro hd
    have h2a : (⟨a, b⟩ : GaussianInt) ∣ (((2 * a : ℤ)) : GaussianInt) := by
      have : (((2 * a : ℤ)) : GaussianInt) = ⟨a, b⟩ + ⟨a, -b⟩ := by
        ext <;> simp; ring
      rw [this]; exact dvd_add dvd_rfl hd
    obtain ⟨e, he⟩ := h2a
    have hnorm := congrArg Zsqrtd.norm he
    rw [Zsqrtd.norm_mul, hn1] at hnorm
    have hnorm' : ((2 * a : ℤ) : GaussianInt).norm = (2 * a) ^ 2 := by
      simp [Zsqrtd.norm_def]; ring
    rw [hnorm'] at hnorm
    have hqz : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    have hdvd : (q : ℤ) ∣ 2 * (a : ℤ) :=
      hqz.dvd_of_dvd_pow (n := 2) ⟨e.norm, hnorm⟩
    rcases hqz.dvd_or_dvd hdvd with h2 | ha
    · have := Int.le_of_dvd (by norm_num) h2; omega
    · have ha' : q ∣ a := by exact_mod_cast ha
      rcases Nat.eq_zero_or_pos a with h0 | hpos
      · subst h0
        have hbq : b ∣ q := ⟨b, by nlinarith [hab']⟩
        rcases hq.eq_one_or_self_of_dvd b hbq with hb | hb
        · subst hb; omega
        · subst hb; nlinarith
      · have := Nat.le_of_dvd hpos ha'
        nlinarith [hab', sq_nonneg (b : ℤ), (by exact_mod_cast this : (q : ℤ) ≤ a)]
  have hcop : IsCoprime (⟨a, b⟩ : GaussianInt) ⟨a, -b⟩ :=
    (Irreducible.coprime_iff_not_dvd hp1.irreducible).2 hndvd
  have hprod : (⟨a, b⟩ : GaussianInt) * ⟨a, -b⟩ = q := by
    ext <;> simp <;> nlinarith
  rw [← hprod]
  exact hcop.mul_dvd hd1 hd2

/-- If `α` has the Schatunowsky property, every odd prime `q` with `q ^ 4 < N α` divides `α`. -/
private lemma dvd_odd_prime {α : GaussianInt} (hα : GHyp α) {q : ℕ} (hq : q.Prime) (hodd : q ≠ 2)
    (hlt : (q : ℤ) ^ 4 < α.norm) : (q : GaussianInt) ∣ α := by
  have h2 := hq.two_le
  have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by
    have := hq.eq_one_or_self_of_dvd 2
    rcases Nat.Prime.eq_two_or_odd hq with h | h
    · exact absurd h hodd
    · omega
  rcases hq4 with h | h
  · refine dvd_split hα hq h (lt_of_le_of_lt ?_ hlt)
    have : (q : ℤ) ≤ q ^ 2 := by nlinarith
    nlinarith
  · exact dvd_inert hα hq h hlt

private lemma dvd_norm {α β : GaussianInt} (h : β ∣ α) : β.norm ∣ α.norm := by
  obtain ⟨c, rfl⟩ := h
  rw [Zsqrtd.norm_mul]; exact dvd_mul_right _ _

/-- The primorial lower bound. -/
private lemma primorial_sq_lt (m : ℕ) (hm : 7 ≤ m) : 2 * (m + 1) ^ 4 < (primorial m) ^ 2 := by
  have h7 : primorial 7 = 210 := by decide
  have h11 : primorial 11 = 2310 := by decide
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hsmall : m ≤ 13
    · by_cases h10 : m ≤ 10
      · have := primorial_mono (show 7 ≤ m from hm)
        rw [h7] at this
        have h4 : (m + 1) ^ 4 ≤ 11 ^ 4 := Nat.pow_le_pow_left (by omega) 4
        nlinarith
      · have := primorial_mono (show 11 ≤ m from by omega)
        rw [h11] at this
        have h4 : (m + 1) ^ 4 ≤ 14 ^ 4 := Nat.pow_le_pow_left (by omega) 4
        nlinarith
    · set h := m / 2 with hh
      have hh7 : 7 ≤ h := by omega
      obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul h (by omega)
      have hih := ih h (by omega) hh7
      have hle : primorial h * p ≤ primorial m := by
        have hsub : (Nat.primesLE h) ∪ {p} ⊆ Nat.primesLE m := by
          intro x hx
          rcases Finset.mem_union.1 hx with hx | hx
          · have := (Nat.mem_primesLE.1 hx)
            exact Nat.mem_primesLE.2 ⟨by omega, this.2⟩
          · rw [Finset.mem_singleton] at hx
            subst hx
            exact Nat.mem_primesLE.2 ⟨by omega, hp⟩
        have hdisj : Disjoint (Nat.primesLE h) {p} := by
          rw [Finset.disjoint_singleton_right]
          intro hmem
          have := (Nat.mem_primesLE.1 hmem).1
          omega
        calc primorial h * p = ∏ x ∈ (Nat.primesLE h) ∪ {p}, x := by
              rw [Finset.prod_union hdisj, Finset.prod_singleton]; rfl
          _ ≤ ∏ x ∈ Nat.primesLE m, x :=
              Finset.prod_le_prod_of_subset_of_one_le hsub
                (fun x hx _ => (Nat.mem_primesLE.1 hx |>.2).one_lt.le)
      have hmh : m + 1 ≤ 2 * (h + 1) := by omega
      have hpow : (m + 1) ^ 4 ≤ 16 * (h + 1) ^ 4 := by
        calc (m + 1) ^ 4 ≤ (2 * (h + 1)) ^ 4 := Nat.pow_le_pow_left hmh 4
          _ = 16 * (h + 1) ^ 4 := by ring
      have hsq : ((primorial h) * p) ^ 2 ≤ (primorial m) ^ 2 := Nat.pow_le_pow_left hle 2
      have hpp : (h + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp1 2
      calc 2 * (m + 1) ^ 4 ≤ 2 * (16 * (h + 1) ^ 4) := by omega
        _ ≤ 2 * (h + 1) ^ 4 * (h + 1) ^ 2 := by
            have : 16 ≤ (h + 1) ^ 2 := by nlinarith
            nlinarith [pow_pos (show 0 < h + 1 by omega) 4]
        _ < (primorial h) ^ 2 * (h + 1) ^ 2 :=
            Nat.mul_lt_mul_of_pos_right hih (by positivity)
        _ ≤ (primorial h) ^ 2 * p ^ 2 := Nat.mul_le_mul_left _ hpp
        _ = ((primorial h) * p) ^ 2 := by ring
        _ ≤ (primorial m) ^ 2 := hsq

private lemma gdvd (a b c d : ℤ) (h : a * a + b * b ≠ 0) (h1 : (a * a + b * b) ∣ a * c + b * d)
    (h2 : (a * a + b * b) ∣ a * d - b * c) :
    (⟨a, b⟩ : GaussianInt) ∣ ⟨c, d⟩ := by
  obtain ⟨k, hk⟩ := h1
  obtain ⟨l, hl⟩ := h2
  refine ⟨⟨k, l⟩, ?_⟩
  ext
  · simp only [Zsqrtd.re_mul, Int.reduceNeg, neg_mul, one_mul]
    apply mul_left_cancel₀ h
    linear_combination a * hk - b * hl
  · simp only [Zsqrtd.im_mul]
    apply mul_left_cancel₀ h
    linear_combination b * hk + a * hl

private lemma not_isUnit_one_add_i : ¬ IsUnit (⟨1, 1⟩ : GaussianInt) :=
  fun h => by
    have := (Zsqrtd.norm_eq_one_iff' (by norm_num) _).2 h
    rw [norm_one_one] at this
    omega

private lemma exists_common {x : GaussianInt} (hx : ¬ IsUnit x) (h7 : x.norm ≤ 7) :
    ∃ d : GaussianInt, ¬ IsUnit d ∧ d ∣ x ∧ d ∣ ⟨5, 5⟩ := by
  obtain ⟨a, b⟩ := x
  have h7' : a * a + b * b ≤ 7 := by
    rw [Zsqrtd.norm_def] at h7; simpa using h7
  have ha : -2 ≤ a ∧ a ≤ 2 := by constructor <;> nlinarith [mul_self_nonneg b]
  have hb : -2 ≤ b ∧ b ≤ 2 := by constructor <;> nlinarith [mul_self_nonneg a]
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  interval_cases a <;> interval_cases b <;>
  first
  | (exfalso; omega)
  | exact absurd (isUnit_of_norm_eq_one (by rw [Zsqrtd.norm_def]; decide)) hx
  | exact ⟨⟨1, 1⟩, not_isUnit_one_add_i, dvd_zero _,
      gdvd 1 1 5 5 (by decide) (by decide) (by decide)⟩
  | exact ⟨⟨1, 1⟩, not_isUnit_one_add_i,
      gdvd _ _ _ _ (by decide) (by decide) (by decide),
      gdvd 1 1 5 5 (by decide) (by decide) (by decide)⟩
  | exact ⟨_, hx, dvd_rfl, gdvd _ _ 5 5 (by decide) (by decide) (by decide)⟩

private lemma norm_five_five : (⟨5, 5⟩ : GaussianInt).norm = 50 := by
  norm_num [Zsqrtd.norm_def]

private lemma five_five_mem : GHyp ⟨5, 5⟩ := by
  intro β h1 h50 hcop
  rw [norm_five_five] at h50
  by_contra hp
  have hnu : ¬ IsUnit β := fun hu => by
    have := (Zsqrtd.norm_eq_one_iff' (by norm_num) _).2 hu
    omega
  have hβ : ¬ Irreducible β := fun hi => hp (irreducible_iff_prime.1 hi)
  rw [irreducible_iff] at hβ
  push Not at hβ
  obtain ⟨x, y, hxy, hx, hy⟩ := hβ hnu
  have hN : x.norm * y.norm = β.norm := by rw [hxy, Zsqrtd.norm_mul]
  have hx0 := GaussianInt.norm_nonneg x
  have hy0 := GaussianInt.norm_nonneg y
  have hx1 := norm_ne_one_of_not_isUnit hx
  have hy1 := norm_ne_one_of_not_isUnit hy
  have hx2 : x.norm ≠ 0 := fun h0 => by rw [h0] at hN; omega
  have hy2 : y.norm ≠ 0 := fun h0 => by rw [h0] at hN; omega
  by_cases hx7 : x.norm ≤ 7
  · obtain ⟨d, hd, hdx, hd5⟩ := exists_common hx hx7
    exact hd (hcop.isUnit_of_dvd' hd5 (hdx.trans ⟨y, hxy⟩))
  · have hy7 : y.norm ≤ 7 := by nlinarith
    obtain ⟨d, hd, hdy, hd5⟩ := exists_common hy hy7
    exact hd (hcop.isUnit_of_dvd' hd5 (hdy.trans ⟨x, by rw [hxy, mul_comm]⟩))

private lemma norm_le_fifty {α : GaussianInt} (hα : GHyp α) : α.norm ≤ 50 := by
  by_contra hA
  push Not at hA
  have hnn := GaussianInt.norm_nonneg α
  have h2 : (2 : ℤ) ∣ α.norm := by
    have := dvd_norm (dvd_two hα (by omega))
    rwa [norm_one_one] at this
  have h25 : (25 : ℤ) ∣ α.norm := by
    have := dvd_norm (dvd_split hα (q := 5) (by decide) (by norm_num) (by norm_num; omega))
    rw [norm_natCast'] at this
    norm_num at this
    exact this
  have h9 : 81 < α.norm → (9 : ℤ) ∣ α.norm := fun h => by
    have := dvd_norm (dvd_inert hα (q := 3) (by decide) (by norm_num) (by norm_num; omega))
    rw [norm_natCast'] at this
    norm_num at this
    exact this
  have h169 : 169 < α.norm → (169 : ℤ) ∣ α.norm := fun h => by
    have := dvd_norm (dvd_split hα (q := 13) (by decide) (by norm_num) (by norm_num; omega))
    rw [norm_natCast'] at this
    norm_num at this
    exact this
  have hbig : 2401 < α.norm := by omega
  obtain ⟨An, hAn⟩ : ∃ n : ℕ, α.norm = n := ⟨α.norm.toNat, (Int.toNat_of_nonneg hnn).symm⟩
  rw [hAn] at hbig
  have hbig' : 2401 < An := by exact_mod_cast hbig
  obtain ⟨s, hs⟩ : ∃ s, s = Nat.sqrt (An - 1) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = Nat.sqrt s := ⟨_, rfl⟩
  have hs1 : s * s ≤ An - 1 := hs ▸ Nat.sqrt_le (An - 1)
  have hs2 : An - 1 < (s + 1) * (s + 1) := hs ▸ Nat.lt_succ_sqrt (An - 1)
  have hm1 : m * m ≤ s := hm ▸ Nat.sqrt_le s
  have hm2 : s < (m + 1) * (m + 1) := hm ▸ Nat.lt_succ_sqrt s
  have hs49 : 49 ≤ s := by
    rw [hs]; apply Nat.le_sqrt.2; omega
  have hm7 : 7 ≤ m := by
    rw [hm]; apply Nat.le_sqrt.2; omega
  have hm4 : m ^ 4 < An := by
    have : m ^ 4 ≤ s * s := by nlinarith
    omega
  have hAm : An ≤ (m + 1) ^ 4 := by
    have : s + 1 ≤ (m + 1) * (m + 1) := hm2
    have : (s + 1) * (s + 1) ≤ (m + 1) ^ 4 := by nlinarith
    omega
  obtain ⟨γ, hγ⟩ := dvd_two hα (by omega)
  have hall : ∀ q ∈ Nat.primesLE m, (q : GaussianInt) ∣ ⟨1, 1⟩ * α := by
    intro q hq
    obtain ⟨hqm, hqp⟩ := Nat.mem_primesLE.1 hq
    by_cases hq2 : q = 2
    · subst hq2
      refine ⟨⟨0, 1⟩ * γ, ?_⟩
      rw [hγ]
      ext <;> simp <;> ring
    · refine Dvd.dvd.mul_left (dvd_odd_prime hα hqp hq2 ?_) _
      rw [hAn]
      have : q ^ 4 ≤ m ^ 4 := Nat.pow_le_pow_left hqm 4
      exact_mod_cast lt_of_le_of_lt this hm4
  set z : GaussianInt := ⟨1, 1⟩ * α with hz
  have hzn : z.norm = 2 * (An : ℤ) := by
    rw [hz, Zsqrtd.norm_mul, norm_one_one, hAn]
  have hre : (primorial m : ℤ) ∣ z.re := by
    rw [Int.natCast_dvd]
    refine Finset.prod_primes_dvd _ (fun p hp => (Nat.mem_primesLE.1 hp).2.prime) (fun p hp => ?_)
    have := (Zsqrtd.intCast_dvd (p : ℤ) z).1 (by simpa using hall p hp)
    exact Int.natCast_dvd.1 this.1
  have him : (primorial m : ℤ) ∣ z.im := by
    rw [Int.natCast_dvd]
    refine Finset.prod_primes_dvd _ (fun p hp => (Nat.mem_primesLE.1 hp).2.prime) (fun p hp => ?_)
    have := (Zsqrtd.intCast_dvd (p : ℤ) z).1 (by simpa using hall p hp)
    exact Int.natCast_dvd.1 this.2
  have hdvd : ((primorial m : ℤ)) ^ 2 ∣ 2 * (An : ℤ) := by
    rw [← hzn, Zsqrtd.norm_def]
    have h1 := pow_dvd_pow_of_dvd hre 2
    have h2 := pow_dvd_pow_of_dvd him 2
    have e : z.re * z.re - -1 * z.im * z.im = z.re ^ 2 + z.im ^ 2 := by ring
    rw [e]
    exact dvd_add h1 h2
  have hle := Int.le_of_dvd (by omega) hdvd
  have hlt := primorial_sq_lt m hm7
  have : primorial m ^ 2 ≤ 2 * An := by exact_mod_cast hle
  omega

private lemma assoc_of_norm_fifty {α : GaussianInt} (hα : GHyp α) (h : α.norm = 50) :
    Associated α ⟨5, 5⟩ := by
  have h1 := dvd_two hα (by omega)
  have h5 : ((5 : ℕ) : GaussianInt) ∣ α :=
    dvd_split hα (q := 5) (by decide) (by norm_num) (by rw [h]; norm_num)
  have hcop : IsCoprime ((5 : ℕ) : GaussianInt) ⟨1, 1⟩ :=
    ⟨1, ⟨-2, 2⟩, by ext <;> simp⟩
  have hd := hcop.mul_dvd h5 h1
  have hprod : ((5 : ℕ) : GaussianInt) * ⟨1, 1⟩ = ⟨5, 5⟩ := by ext <;> simp
  rw [hprod] at hd
  obtain ⟨c, hc⟩ := hd
  have hcn : c.norm = 1 := by
    have := congrArg Zsqrtd.norm hc
    rw [Zsqrtd.norm_mul, norm_five_five, h] at this
    omega
  have hu := isUnit_of_norm_eq_one hcn
  refine Associated.symm ?_
  exact ⟨hu.unit, by rw [IsUnit.unit_spec, hc]⟩

/-- **Dalezman's Schatunowsky theorem for the Gaussian integers.** Let $N(a + bi) = a^2 + b^2$ be
the norm on the Gaussian integers $\mathbb{Z}[i]$, and let $S$ be the set of
$\alpha \in \mathbb{Z}[i]$ such that every $\beta \in \mathbb{Z}[i]$ coprime to $\alpha$ with
$1 < N(\beta) < N(\alpha)$ is a Gaussian prime. Then $5 + 5i \in S$, every element of $S$ has
norm at most $50$, and every element of $S$ of norm $50$ is an associate of $5 + 5i$.

Source: Hirofumi Nakai, Ken Sasaki and Konoka Yoshida, *Schatunowsky-type Theorems for Imaginary
Quadratic Integer Rings of Class Number One*, INTEGERS 26 (2026), Article A110, Theorem 3,
quoting Dalezman (`integers-2026-A110-thm-3`). -/
theorem gaussianInt_schatunowsky_max_norm_five_add_five_i :
    let S : Set GaussianInt :=
      {α | ∀ β : GaussianInt, 1 < β.norm → β.norm < α.norm → IsCoprime α β → Prime β}
    (⟨5, 5⟩ : GaussianInt) ∈ S ∧ (∀ α ∈ S, α.norm ≤ 50) ∧
      ∀ α ∈ S, α.norm = 50 → Associated α ⟨5, 5⟩ :=
  ⟨five_five_mem, fun _ hα => norm_le_fifty hα, fun _ hα h => assoc_of_norm_fifty hα h⟩

end MetaMathlibExt
