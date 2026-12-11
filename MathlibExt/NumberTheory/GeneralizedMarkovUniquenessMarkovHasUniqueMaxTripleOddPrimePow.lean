/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessMulEMul
import MathlibExt.NumberTheory.GeneralizedMarkovModuloFour
import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessPairwiseCoprime
import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessExistsUniqueMemGenCohnTree
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.LinearCombination
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessHasUniqueMaxGenMarkovTripleOfCongruenceCountLeTwo


/-!
# Uniqueness for odd prime powers and twice odd prime powers

Classical Markov numbers of these forms have a unique maximal triple up to endpoint order.
The proof uses maximal witnesses, quadratic residues, and characteristic-number uniqueness.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Theorem 1.3 (citing Aigner,
Corollary 3.20).
-/

namespace MetaMathlibExt

@[expose] public section

private theorem maximal_witnesses {b : ℕ} (hb : IsGenMarkovNumber 0 b) :
    ∃ a c, IsGenMarkovTriple 0 a b c ∧ a ≤ b ∧ c ≤ b := by
  classical
  have hex : ∃ n : ℕ, ∃ a c, IsGenMarkovTriple 0 a b c ∧ a + c = n := by
    obtain ⟨a, c, ht⟩ := hb
    exact ⟨a + c, a, c, ht, rfl⟩
  obtain ⟨a, c, ht, hn⟩ := Nat.find_spec hex
  have hmin (u v : ℕ) (huv : IsGenMarkovTriple 0 u b v) : a + c ≤ u + v := by
    rw [hn]
    exact Nat.find_min' hex ⟨u, v, huv, rfl⟩
  have ordered (a c : ℕ) (h : IsGenMarkovTriple 0 a b c) (hac : a ≤ c)
      (hmin : ∀ u v, IsGenMarkovTriple 0 u b v → a + c ≤ u + v) : c ≤ b := by
    by_contra hcb
    have hbc : b < c := by omega
    have he : (a : ℤ) ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c := by
      exact_mod_cast (by simpa using h.2.2.2 : a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c)
    have hi : IsInducedGenSecondMarkovSolution 0 (3 * a) (3 * b) (3 * c) := by
      refine ⟨mul_pos (by norm_num) (by exact_mod_cast h.1),
        mul_pos (by norm_num) (by exact_mod_cast h.2.1),
        mul_pos (by norm_num) (by exact_mod_cast h.2.2.1), ?_, by simp, by simp, by simp⟩
      norm_num
      linear_combination 9 * he
    have hj := hi.vieta.1
    let d : ℤ := 3 * (a : ℤ) * b - c
    have hd : 0 < d := by
      have := hj.2.1
      dsimp [d]
      norm_num at this
      nlinarith only [this]
    have hdcast : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd.le
    have ht' : IsGenMarkovTriple 0 a b d.toNat := by
      refine ⟨h.1, h.2.1, by omega, ?_⟩
      have hjEq := hj.2.2.2.1
      have he' : (a : ℤ) ^ 2 + b ^ 2 + (d.toNat : ℤ) ^ 2 =
          3 * a * b * (d.toNat : ℤ) := by
        rw [hdcast]
        dsimp [d]
        norm_num at hjEq
        nlinarith only [hjEq]
      have heN : a ^ 2 + b ^ 2 + d.toNat ^ 2 = 3 * a * b * d.toNat := by
        exact_mod_cast he'
      simpa using heN
    have hcd : (c : ℤ) ≤ d := by
      have := hmin a d.toNat ht'
      omega
    have ha : (1 : ℤ) ≤ a := by exact_mod_cast h.1
    have hbpos : (1 : ℤ) ≤ b := by exact_mod_cast h.2.1
    have hacZ : (a : ℤ) ≤ c := by exact_mod_cast hac
    have hbcZ : (b : ℤ) < c := by exact_mod_cast hbc
    have hs (s t : ℤ) (hs : 1 ≤ s) (ht : 0 ≤ t) (hst : s ≤ t) :
        s ^ 2 + 2 * t ^ 2 ≤ 3 * s * t ^ 2 := by
      have hsq : s ^ 2 ≤ t ^ 2 := by nlinarith
      have hm : 0 ≤ (s - 1) * t ^ 2 := mul_nonneg (by omega) (sq_nonneg t)
      nlinarith only [hsq, hm]
    rcases le_total a b with hab | hba
    · have hf := hs a b ha (by omega) (by exact_mod_cast hab)
      have hfac : 0 < ((c : ℤ) - b) * (d - b) := mul_pos (by omega) (by omega)
      have hp : (c : ℤ) * d = a ^ 2 + b ^ 2 := by dsimp [d]; nlinarith only [he]
      have hr : d + c = 3 * (a : ℤ) * b := by dsimp [d]; ring
      nlinarith only [hf, hfac, hp, congrArg (fun z : ℤ => (b : ℤ) * z) hr]
    · have hf := hs b a hbpos (by omega) (by exact_mod_cast hba)
      have hp : (c : ℤ) * d = a ^ 2 + b ^ 2 := by dsimp [d]; nlinarith only [he]
      have hr : d + c = 3 * (a : ℤ) * b := by dsimp [d]; ring
      have hstrict : 0 < ((c : ℤ) - a) * (d - a) := by
        have hne : a ≠ c := by
          intro heq
          have hc1 : c = 1 := by
            have hc := h.pairwise_coprime.2.2
            rw [heq, Nat.coprime_self] at hc
            exact hc
          omega
        exact mul_pos (by omega) (by omega)
      nlinarith only [hf, hstrict, hp, congrArg (fun z : ℤ => (a : ℤ) * z) hr]
  rcases le_total a c with hac | hca
  · have hcb := ordered a c ht hac hmin
    exact ⟨a, c, ht, hac.trans hcb, hcb⟩
  · have hs : IsGenMarkovTriple 0 c b a :=
      ⟨ht.2.2.1, ht.2.1, ht.1, by nlinarith only [ht.2.2.2]⟩
    have hab := ordered c a hs hca (fun u v huv => by have := hmin u v huv; omega)
    exact ⟨a, c, ht, hab, hca.trans hab⟩

private theorem characteristic_residue {a b c : ℕ} (hb : 1 < b)
    (h : IsGenMarkovTriple 0 a b c) :
    ∃ x : ℕ, 0 < x ∧ x < b ∧ (b : ℤ) ∣ a * x - c ∧
      (b : ℤ) ∣ (x : ℤ) ^ 2 + 1 := by
  have : NeZero b := ⟨by omega⟩
  let z : ZMod b := (a : ZMod b)⁻¹ * c
  have hu := ZMod.coe_mul_inv_eq_one a h.pairwise_coprime.1
  have haz : (a : ZMod b) * z = c := by
    dsimp [z]
    rw [← mul_assoc, hu, one_mul]
  have he : (a : ZMod b) ^ 2 + (c : ZMod b) ^ 2 = 0 := by
    have ht := congrArg (fun n : ℕ => (n : ZMod b)) h.2.2.2
    simpa using ht
  have hz : z ^ 2 + 1 = 0 := by
    have hmul : (a : ZMod b) ^ 2 * (z ^ 2 + 1) = 0 := by
      calc
        (a : ZMod b) ^ 2 * (z ^ 2 + 1) = a ^ 2 + ((a : ZMod b) * z) ^ 2 := by ring
        _ = 0 := by rw [haz]; exact he
    have hc := congrArg (fun w : ZMod b => (a : ZMod b)⁻¹ ^ 2 * w) hmul
    have hinv : (a : ZMod b)⁻¹ * a = 1 := by simpa [mul_comm] using hu
    have hi : (a : ZMod b)⁻¹ ^ 2 * a ^ 2 = 1 := by rw [← mul_pow, hinv, one_pow]
    simpa [← mul_assoc, hi] using hc
  have hne : z ≠ 0 := by
    intro hez
    have hone : (1 : ZMod b) = 0 := by simpa [hez] using hz
    have hd : b ∣ 1 := (ZMod.natCast_eq_zero_iff 1 b).mp (by simpa using hone)
    have := Nat.le_of_dvd (by decide : 0 < 1) hd
    omega
  refine ⟨z.val, ?_, ZMod.val_lt z, ?_, ?_⟩
  · by_contra hn
    have hv : z.val = 0 := by omega
    apply hne
    rw [← ZMod.natCast_zmod_val z, hv, Nat.cast_zero]
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ b).mp
    push_cast
    rw [ZMod.natCast_zmod_val z, haz, sub_self]
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ b).mp
    push_cast
    rw [ZMod.natCast_zmod_val z]
    exact hz

private theorem roots_agree_up_to_sign {p m b x y : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hm : 1 ≤ m) (hbp : b = p ^ m ∨ b = 2 * p ^ m)
    (hx : (b : ℤ) ∣ (x : ℤ) ^ 2 + 1) (hy : (b : ℤ) ∣ (y : ℤ) ^ 2 + 1) :
    (b : ℤ) ∣ (x : ℤ) - y ∨ (b : ℤ) ∣ (x : ℤ) + y := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpq : (p : ℤ) ∣ (p : ℤ) ^ m := dvd_pow_self _ (by omega)
  have hqb : (p : ℤ) ^ m ∣ b := by
    rcases hbp with rfl | rfl <;> exact_mod_cast (by simp : p ^ m ∣ _)
  have hprod : (p : ℤ) ^ m ∣ ((x : ℤ) - y) * (x + y) := by
    convert dvd_sub (hqb.trans hx) (hqb.trans hy) using 1
    ring
  have hpnot2 : ¬ (p : ℤ) ∣ 2 := by
    intro hd
    have hd' : p ∣ 2 := by exact_mod_cast hd
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd')
  have hpnotx : ¬ (p : ℤ) ∣ x := by
    intro hd
    apply hpZ.not_dvd_one
    simpa using dvd_sub (hpq.trans (hqb.trans hx)) (dvd_pow hd (by decide : 2 ≠ 0))
  have hboth : ¬ ((p : ℤ) ∣ (x : ℤ) - y ∧ (p : ℤ) ∣ (x : ℤ) + y) := by
    rintro ⟨hd, hs⟩
    have h2x : (p : ℤ) ∣ 2 * (x : ℤ) := by
      convert dvd_add hd hs using 1
      ring
    exact (hpZ.dvd_mul.mp h2x).elim hpnot2 hpnotx
  have hsign : (p : ℤ) ^ m ∣ (x : ℤ) - y ∨ (p : ℤ) ^ m ∣ (x : ℤ) + y := by
    by_cases hd : (p : ℤ) ∣ (x : ℤ) - y
    · exact Or.inl (hpZ.pow_dvd_of_dvd_mul_right m (fun hs => hboth ⟨hd, hs⟩) hprod)
    · exact Or.inr (hpZ.pow_dvd_of_dvd_mul_left m hd hprod)
  rcases hbp with rfl | rfl
  · simpa using hsign
  · have even_root (z : ℕ) (hz : ((2 * p ^ m : ℕ) : ℤ) ∣ (z : ℤ) ^ 2 + 1) :
        (z : ℤ) % 2 = 1 := by
      have h2 : (2 : ℤ) ∣ (z : ℤ) ^ 2 + 1 := dvd_trans (by simp) hz
      have he := Int.emod_eq_zero_of_dvd h2
      have hne : (z : ℤ) % 2 ≠ 0 := by
        intro hzero
        simp [Int.add_emod, pow_two, Int.mul_emod, hzero] at he
      omega
    have hxodd := even_root x hx
    have hyodd := even_root y hy
    have hdiff : (2 : ℤ) ∣ (x : ℤ) - y := by omega
    have hsum : (2 : ℤ) ∣ (x : ℤ) + y := by omega
    have hcop : Nat.Coprime 2 p := (Nat.coprime_two_left).mpr (hp.odd_of_ne_two hp2)
    have hc : IsCoprime (2 : ℤ) ((p : ℤ) ^ m) := by
      exact_mod_cast (hcop.pow_right m).cast (R := ℤ)
    rcases hsign with hd | hs
    · exact Or.inl (by simpa using hc.mul_dvd hdiff hd)
    · exact Or.inr (by simpa using hc.mul_dvd hsum hs)

/-- **Uniqueness for Markov numbers $p^m$ and $2p^m$ with $p$ an odd prime.** Let $p$ be an odd
prime and $m \ge 1$. If $b = p^m$ or $b = 2p^m$ is a Markov number (a $0$-generalized Markov
number), then $b$ is the maximum of a unique Markov triple up to order.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Theorem 1.3 (citing Aigner,
Corollary 3.20). -/
public theorem markov_hasUniqueMaxTriple_odd_prime_pow {b p m : ℕ}
    (hb : IsGenMarkovNumber 0 b) (hp : p.Prime) (hp2 : p ≠ 2) (hm : 1 ≤ m)
    (hbp : b = p ^ m ∨ b = 2 * p ^ m) : HasUniqueMaxGenMarkovTriple 0 b
    := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpb : p ≤ b := by
    have hpm : p ≤ p ^ m := Nat.le_self_pow (by omega : m ≠ 0) p
    rcases hbp with rfl | rfl <;> omega
  have hb3 : 3 ≤ b := hp3.trans hpb
  obtain ⟨a, c, ht, hab, hcb⟩ := maximal_witnesses hb
  obtain ⟨x, hxpos, hxlt, hux, hxroot⟩ := characteristic_residue (by omega) ht
  have hb5 : 5 ≤ b := by
    by_contra hn
    have hb34 : b = 3 ∨ b = 4 := by omega
    rcases hb34 with rfl | rfl
    · have hx12 : x = 1 ∨ x = 2 := by omega
      rcases hx12 with rfl | rfl <;> norm_num at hxroot
    · have hf := mod_four_eq_two_of_four_dvd_genMarkovNumber hb (by decide)
      norm_num at hf
  refine ⟨a, c, ht, hab, hcb, ?_⟩
  intro a' c' ht' ha'b hc'b
  obtain ⟨y, _, _, huy, hyroot⟩ := characteristic_residue (by omega) ht'
  have hus : (b : ℤ) ∣ a' * x - c' ∨ (b : ℤ) ∣ a' * x + c' := by
    rcases roots_agree_up_to_sign hp hp2 hm hbp hxroot hyroot with hd | hs
    · left
      convert dvd_add (dvd_mul_of_dvd_left hd (a' : ℤ)) huy using 1
      ring
    · right
      convert dvd_sub (dvd_mul_of_dvd_left hs (a' : ℤ)) huy using 1
      ring
  exact markov_eq_of_characteristic_number_eq hb5
    ⟨ht'.2.1, ht'.1, ht'.2.2.1, by nlinarith only [ht'.2.2.2]⟩
    ⟨ht.2.1, ht.1, ht.2.2.1, by nlinarith only [ht.2.2.2]⟩
    ⟨ha'b, hc'b⟩ ⟨hab, hcb⟩ ⟨hxpos, hxlt⟩ hus (Or.inl hux)

end

end MetaMathlibExt
