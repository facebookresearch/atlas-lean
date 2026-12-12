/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessMulEMul
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.GeneralizedMarkovTreeComputation
import MathlibExt.NumberTheory.GeneralizedMarkovEvenParameter
import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessPairwiseCoprime
import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessExistsUniqueMemGenCohnTree
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessHasUniqueMaxGenMarkovTripleOfCongruenceCountLeTwo


/-!
# Uniqueness for odd prime-power generalized Markov numbers

For a natural parameter $k$ and an exponent at least two, a generalized Markov number equal
to an odd prime power or twice an odd prime power is the maximum of a unique generalized
Markov triple up to order, when the prime does not divide $k^2 - 4$ in $\mathbb{Z}$. The proof
uses normalized Cohn matrices and the two possible congruence roots.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Theorem 4.10.
-/

namespace MetaMathlibExt

@[expose] public section

private theorem normalized_relations {k a b c : ℕ} {P Q R : Matrix (Fin 2) (Fin 2) ℤ}
    (h : IsGenCohnTriple k P Q R a b c) :
    (Q 0 0 - k * b) * a = b * (P 0 0 - k * (a - 1 : ℤ)) + c ∧
      ((k + 1 : ℤ) * b - Q 0 0) * c =
        b * ((k + 1 : ℤ) * c - R 0 0) + a + k * c := by
  obtain ⟨hP, hQ, hR, he, hp, hq, hr, _⟩ := h
  have hprod : P * R = Q + genCohnS k := (eq_sub_iff_add_eq.mp he).symm
  have hleft : P.adjugate * (Q + genCohnS k) = R := by
    rw [← hprod, ← mul_assoc, Matrix.adjugate_mul, hP.det_eq_one, one_smul, one_mul]
  have hright : (Q + genCohnS k) * R.adjugate = P := by
    rw [← hprod, mul_assoc, Matrix.mul_adjugate, hR.det_eq_one, one_smul, mul_one]
  have hl : P 1 1 * (b : ℤ) - (a : ℤ) * (Q 1 1 + k) = c := by
    simpa [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      genCohnS_apply, hp, hq, hr, sub_eq_add_neg] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) hleft
  have hh : -((Q 0 0 + k) * (c : ℤ)) + (b : ℤ) * R 0 0 = a := by
    simpa [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      genCohnS_apply, hp, hq, hr] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) hright
  obtain ⟨_, n, hn, _, htP⟩ := hP
  obtain ⟨_, n', hn', _, htQ⟩ := hQ
  have hnP : n = a := by exact_mod_cast hn.symm.trans hp
  have hnQ : n' = b := by exact_mod_cast hn'.symm.trans hq
  rw [hnP, Matrix.trace_fin_two] at htP
  rw [hnQ, Matrix.trace_fin_two] at htQ
  constructor
  · linear_combination (a : ℤ) * htQ - (b : ℤ) * htP + hl
  · linear_combination hh

private theorem normalized_bounds (k : ℕ) (w : List Bool) :
    let T := genCohnTree k 0 w
    0 ≤ T.1 0 0 - k * (T.1 0 1 - 1) ∧
      T.2.2 0 0 ≤ (k + 1 : ℤ) * T.2.2 0 1 ∧
      k * T.2.1 0 1 < T.2.1 0 0 ∧
      T.2.1 0 0 < (k + 1 : ℤ) * T.2.1 0 1 := by
  induction w using List.reverseRecOn with
  | nil =>
    simp [genCohnTree, wideGenCohnTree, genCohnPath, genCohnStep, genCohnP1,
      genCohnQ1, genCohnS]
    constructor <;> nlinarith only [Nat.zero_le k]
  | append_singleton w d ih =>
    have ht := (wideGenCohnTree_isGenCohnTriple k 0).1 (false :: (w ++ [d]))
    have hstep : genCohnTree k 0 (w ++ [d]) = genCohnStep k d (genCohnTree k 0 w) := by
      simp [genCohnTree, wideGenCohnTree, genCohnPath, List.foldl_append]
    have hparent := (wideGenCohnTree_isGenCohnTriple k 0).1 (false :: w)
    change IsGenCohnTriple k (genCohnTree k 0 (w ++ [d])).1
      (genCohnTree k 0 (w ++ [d])).2.1 (genCohnTree k 0 (w ++ [d])).2.2 _ _ _ at ht
    rw [hstep] at ht ⊢
    change IsGenCohnTriple k (genCohnTree k 0 w).1 (genCohnTree k 0 w).2.1
      (genCohnTree k 0 w).2.2 _ _ _ at hparent
    generalize genCohnTree k 0 w = T at ih hparent ht ⊢
    obtain ⟨P, Q, R⟩ := T
    change IsGenCohnTriple k P Q R _ _ _ at hparent
    obtain ⟨_, _, _, _, hp, hq, hr, ha, hb, hc, _⟩ := hparent
    dsimp only at ih
    cases d
    · rw [genCohnStep_false] at ht ⊢
      dsimp only at ht ⊢
      obtain ⟨_, hb', _, _⟩ := ht.2.2.2.2.2.2.2
      obtain ⟨hp', hq', hr'⟩ := ht.upper_right_entries
      have rel := normalized_relations ht
      rw [← hp', ← hq', ← hr'] at rel
      have hapos : (0 : ℤ) < P 0 1 := by rw [hp]; exact_mod_cast ha
      have hcpos : (0 : ℤ) < Q 0 1 := by rw [hq]; exact_mod_cast hb
      have hbpos : (0 : ℤ) < (P * Q - genCohnS k) 0 1 := by
        rw [hq']; exact_mod_cast hb'
      refine ⟨ih.1, ih.2.2.2.le, ?_, ?_⟩
      · apply sub_pos.mp
        apply pos_of_mul_pos_left (b := P 0 1) _ hapos.le
        rw [rel.1]
        exact add_pos_of_nonneg_of_pos (mul_nonneg hbpos.le ih.1) hcpos
      · apply sub_pos.mp
        apply pos_of_mul_pos_left (b := Q 0 1) _ hcpos.le
        rw [rel.2]
        exact add_pos_of_pos_of_nonneg
          (add_pos_of_nonneg_of_pos
            (mul_nonneg hbpos.le (sub_nonneg.mpr ih.2.2.2.le)) hapos)
          (mul_nonneg (Int.natCast_nonneg k) hcpos.le)
    · rw [genCohnStep_true] at ht ⊢
      dsimp only at ht ⊢
      obtain ⟨_, hb', _, _⟩ := ht.2.2.2.2.2.2.2
      obtain ⟨hp', hq', hr'⟩ := ht.upper_right_entries
      have rel := normalized_relations ht
      rw [← hp', ← hq', ← hr'] at rel
      have hapos : (0 : ℤ) < Q 0 1 := by rw [hq]; exact_mod_cast hb
      have hcpos : (0 : ℤ) < R 0 1 := by rw [hr]; exact_mod_cast hc
      have hbpos : (0 : ℤ) < (Q * R - genCohnS k) 0 1 := by
        rw [hq']; exact_mod_cast hb'
      have hlower : 0 ≤ Q 0 0 - k * (Q 0 1 - 1) := by
        nlinarith only [ih.2.2.1, Int.natCast_nonneg k]
      refine ⟨hlower, ih.2.1, ?_, ?_⟩
      · apply sub_pos.mp
        apply pos_of_mul_pos_left (b := Q 0 1) _ hapos.le
        rw [rel.1]
        exact add_pos_of_nonneg_of_pos (mul_nonneg hbpos.le hlower) hcpos
      · apply sub_pos.mp
        apply pos_of_mul_pos_left (b := R 0 1) _ hcpos.le
        rw [rel.2]
        exact add_pos_of_pos_of_nonneg
          (add_pos_of_nonneg_of_pos (mul_nonneg hbpos.le (sub_nonneg.mpr ih.2.1)) hapos)
          (mul_nonneg (Int.natCast_nonneg k) hcpos.le)

private theorem cohn_witness {k a b c : ℕ} (hb : 1 < b)
    (h : IsGenMarkovTriple k a b c) (hab : a ≤ b) (hcb : c ≤ b) :
    ∃ (w : List Bool) (x : ℤ),
      IsGenCohnTriple k (genCohnTree k 0 w).1 (genCohnTree k 0 w).2.1
        (genCohnTree k 0 w).2.2 a b c ∧
      (genCohnTree k 0 w).2.1 0 0 = k * b + x ∧
      0 < x ∧ x < b ∧ (b : ℤ) ∣ a * x - c ∧ (b : ℤ) ∣ x ^ 2 + k * x + 1 := by
  have hab' : a < b := lt_of_le_of_ne hab fun he => by
    have hc : Nat.Coprime b b := he ▸ h.pairwise_coprime.1
    exact hb.ne' (by simpa [Nat.Coprime] using hc)
  have hcb' : c < b := lt_of_le_of_ne hcb fun he => by
    have hc : Nat.Coprime b b := he ▸ h.pairwise_coprime.2.1
    exact hb.ne' (by simpa [Nat.Coprime] using hc)
  obtain ⟨w, hw, _⟩ := (genMarkovTree_isGenMarkovTriple_and_once k).2 a b c h hab' hcb'
  have hT := (wideGenCohnTree_isGenCohnTriple k 0).1 (false :: w)
  rw [wideGenMarkovTree_cons, hw] at hT
  change IsGenCohnTriple k (genCohnTree k 0 w).1 (genCohnTree k 0 w).2.1
    (genCohnTree k 0 w).2.2 a b c at hT
  obtain ⟨_, hq, _⟩ := hT.upper_right_entries
  have bounds := normalized_bounds k w
  dsimp only at bounds
  rw [hq] at bounds
  let Q := (genCohnTree k 0 w).2.1
  let x : ℤ := Q 0 0 - k * b
  refine ⟨w, x, hT, by dsimp [x, Q]; ring, sub_pos.mpr bounds.2.2.1, ?_, ?_, ?_⟩
  · dsimp [x, Q]
    linarith only [bounds.2.2.2]
  · have rel := (normalized_relations hT).1
    refine ⟨(genCohnTree k 0 w).1 0 0 - k * (a - 1 : ℤ), ?_⟩
    dsimp [x, Q]
    linear_combination rel
  · have hdet := hT.2.1.det_eq_one
    rw [Matrix.det_fin_two, hq] at hdet
    obtain ⟨_, n, hn, _, htr⟩ := hT.2.1
    have hn' : n = b := by exact_mod_cast hn.symm.trans hq
    rw [hn', Matrix.trace_fin_two] at htr
    refine ⟨(3 + 3 * (k : ℤ)) * Q 0 0 - Q 1 0 -
      k * (2 * Q 0 0 - k * b + k), ?_⟩
    dsimp [x, Q]
    linear_combination -hdet + (genCohnTree k 0 w).2.1 0 0 * htr

private theorem same_residue {k a b c a' c' : ℕ} {x : ℤ}
    {w w' : List Bool}
    (h : IsGenCohnTriple k (genCohnTree k 0 w).1 (genCohnTree k 0 w).2.1
      (genCohnTree k 0 w).2.2 a b c)
    (h' : IsGenCohnTriple k (genCohnTree k 0 w').1 (genCohnTree k 0 w').2.1
      (genCohnTree k 0 w').2.2 a' b c')
    (hx : (genCohnTree k 0 w).2.1 0 0 = k * b + x)
    (hx' : (genCohnTree k 0 w').2.1 0 0 = k * b + x) : a = a' ∧ c = c' := by
  obtain ⟨hp, hq, hr⟩ := h.upper_right_entries
  obtain ⟨hp', hq', hr'⟩ := h'.upper_right_entries
  have e₀₀ := hx.trans hx'.symm
  have e₀₁ := hq.trans hq'.symm
  have trace_eq {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : IsGenCohnMatrix k M)
      (hMb : M 0 1 = b) : M.trace = (3 + 3 * k) * b - k := by
    obtain ⟨_, n, hn, _, ht⟩ := hM
    have hn' : n = b := by exact_mod_cast hn.symm.trans hMb
    simpa only [hn'] using ht
  have ht := (trace_eq h.2.1 hq).trans (trace_eq h'.2.1 hq').symm
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two, e₀₀] at ht
  have e₁₁ : (genCohnTree k 0 w).2.1 1 1 = (genCohnTree k 0 w').2.1 1 1 := by omega
  have hd := h.2.1.det_eq_one.trans h'.2.1.det_eq_one.symm
  rw [Matrix.det_fin_two, Matrix.det_fin_two, e₀₀, e₁₁, hq, hq'] at hd
  have hb : (0 : ℤ) < b := by exact_mod_cast h.2.2.2.2.2.2.2.2.1
  have e₁₀ : (genCohnTree k 0 w).2.1 1 0 = (genCohnTree k 0 w').2.1 1 0 := by
    apply (mul_left_cancel₀ (ne_of_gt hb))
    linear_combination -hd
  have e : (genCohnTree k 0 w).2.1 = (genCohnTree k 0 w').2.1 := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact e₀₀
    · exact e₀₁
    · exact e₁₀
    · exact e₁₁
  have hw := genCohnTree_snd_injective k 0 e
  rw [hw] at hp hr
  exact ⟨by exact_mod_cast hp.symm.trans hp', by exact_mod_cast hr.symm.trans hr'⟩

private theorem roots_prime_power {p m k : ℕ} (hp : p.Prime) (hm : 2 ≤ m)
    (hk : ¬ (p : ℤ) ∣ (k : ℤ) ^ 2 - 4) {x y : ℤ}
    (hx : (p : ℤ) ^ m ∣ x ^ 2 + k * x + 1)
    (hy : (p : ℤ) ^ m ∣ y ^ 2 + k * y + 1) :
    (p : ℤ) ^ m ∣ x - y ∨ (p : ℤ) ^ m ∣ x + y + k := by
  have hpZ := Nat.prime_iff_prime_int.mp hp
  have hpm : (p : ℤ) ∣ (p : ℤ) ^ m := dvd_pow_self _ (by omega)
  have hprod : (p : ℤ) ^ m ∣ (x - y) * (x + y + k) := by
    convert dvd_sub hx hy using 1; ring
  have hnotboth : ¬ ((p : ℤ) ∣ x - y ∧ (p : ℤ) ∣ x + y + k) := by
    rintro ⟨hd, hs⟩
    have hderiv : (p : ℤ) ∣ 2 * x + k := by
      convert dvd_add hd hs using 1; ring
    apply hk
    have hd₂ : (p : ℤ) ∣ (2 * x + k) ^ 2 := dvd_pow hderiv (by decide)
    convert dvd_sub hd₂ (dvd_mul_of_dvd_right (hpm.trans hx) 4)
      using 1; ring
  rcases hpZ.dvd_or_dvd (hpm.trans hprod) with hd | hs
  · exact Or.inl (hpZ.pow_dvd_of_dvd_mul_right m (fun hs => hnotboth ⟨hd, hs⟩) hprod)
  · exact Or.inr (hpZ.pow_dvd_of_dvd_mul_left m (fun hd => hnotboth ⟨hd, hs⟩) hprod)

private theorem roots_alternatives {k b p m : ℕ} (hb : IsGenMarkovNumber k b)
    (hp : p.Prime) (hp2 : p ≠ 2) (hm : 2 ≤ m)
    (hbp : b = p ^ m ∨ b = 2 * p ^ m) (hk : ¬ (p : ℤ) ∣ (k : ℤ) ^ 2 - 4)
    {x y : ℤ} (hx : (b : ℤ) ∣ x ^ 2 + k * x + 1)
    (hy : (b : ℤ) ∣ y ^ 2 + k * y + 1) :
    (b : ℤ) ∣ x - y ∨ (b : ℤ) ∣ x + y + k := by
  rcases hbp with rfl | rfl
  · exact roots_prime_power hp hm hk hx hy
  · have hkEven := even_of_even_genMarkovNumber hb (by exact ⟨p ^ m, by omega⟩)
    have hk₂ : (2 : ℤ) ∣ k := by exact_mod_cast hkEven.two_dvd
    have htwo : (2 : ℤ) ∣ (2 * p ^ m : ℕ) := by
      exact_mod_cast (dvd_mul_right 2 (p ^ m))
    have odd_root (z : ℤ) (hz : ((2 * p ^ m : ℕ) : ℤ) ∣ z ^ 2 + k * z + 1) :
        z % 2 = 1 := by
      have hz₂ := htwo.trans hz
      by_cases he : z % 2 = 0
      · have hzd : (2 : ℤ) ∣ z := Int.dvd_of_emod_eq_zero he
        have hzsq : (2 : ℤ) ∣ z ^ 2 := dvd_pow hzd (by decide)
        have h₁ : (2 : ℤ) ∣ 1 := by
          convert dvd_sub hz₂ (dvd_add hzsq
            (dvd_mul_of_dvd_left hk₂ z)) using 1; ring
        norm_num at h₁
      · omega
    have hxodd := odd_root x hx
    have hyodd := odd_root y hy
    have hdiff₂ : (2 : ℤ) ∣ x - y := Int.modEq_iff_dvd.mp (by
      change y % 2 = x % 2
      rw [hxodd, hyodd])
    have hsum₂ : (2 : ℤ) ∣ x + y + k := by
      apply Int.dvd_of_emod_eq_zero
      have hkmod := Int.emod_eq_zero_of_dvd hk₂
      simp [Int.add_emod, hxodd, hyodd, hkmod]
    have hpTwo : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr fun hd =>
      hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
    have hcop : IsCoprime (2 : ℤ) ((p : ℤ) ^ m) := by
      exact_mod_cast (hpTwo.pow_left m).symm
    have hpow : (p : ℤ) ^ m ∣ (2 * p ^ m : ℕ) := by
      exact_mod_cast (dvd_mul_left (p ^ m) 2)
    exact (roots_prime_power hp hm hk (hpow.trans hx) (hpow.trans hy)).imp
      (fun hd => by simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using
        hcop.mul_dvd hdiff₂ hd)
      (fun hs => by simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using
        hcop.mul_dvd hsum₂ hs)

private theorem residue_eq {b : ℕ} {x y : ℤ} (hx : 0 ≤ x) (hxb : x < b)
    (hy : 0 ≤ y) (hyb : y < b) (hd : (b : ℤ) ∣ x - y) : x = y := by
  have hmod := Int.modEq_iff_dvd.mpr hd
  rw [Int.ModEq, Int.emod_eq_of_lt hx hxb, Int.emod_eq_of_lt hy hyb] at hmod
  exact hmod.symm

private theorem swapped_residues {k a b c : ℕ} {x y : ℤ}
    (h : IsGenMarkovTriple k a b c)
    (hx : (b : ℤ) ∣ a * x - c) (hy : (b : ℤ) ∣ c * y - a) :
    (b : ℤ) ∣ x + y + k := by
  have he : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 +
      k * (b * (c : ℤ) + c * a + a * b) = (3 + 3 * (k : ℤ)) * a * b * c := by
    exact_mod_cast h.2.2.2
  have hform : (b : ℤ) ∣ (a : ℤ) ^ 2 + c ^ 2 + k * a * c := by
    refine ⟨(3 + 3 * (k : ℤ)) * a * c - b - k * (a + c), ?_⟩
    linear_combination he
  have hprod : (b : ℤ) ∣ ((a : ℤ) * c) * (x + y + k) := by
    convert dvd_add (dvd_add (dvd_mul_of_dvd_left hx c)
      (dvd_mul_of_dvd_left hy a)) hform using 1; ring
  exact (h.pairwise_coprime.1.symm.mul_right h.pairwise_coprime.2.1).isCoprime
    |>.dvd_of_dvd_mul_left hprod

private theorem maximal_unique {k b p m a c : ℕ}
    (h : IsGenMarkovTriple k a b c) (hab : a ≤ b) (hcb : c ≤ b)
    (hp : p.Prime) (hp2 : p ≠ 2) (hm : 2 ≤ m)
    (hbp : b = p ^ m ∨ b = 2 * p ^ m) (hk : ¬ (p : ℤ) ∣ (k : ℤ) ^ 2 - 4)
    (a' c' : ℕ) (h' : IsGenMarkovTriple k a' b c') (hab' : a' ≤ b) (hcb' : c' ≤ b) :
    (a' = a ∧ c' = c) ∨ (a' = c ∧ c' = a) := by
  have hb : 1 < b := by
    have hpow : 1 < p ^ m := Nat.one_lt_pow (by omega) hp.one_lt
    rcases hbp with rfl | rfl <;> omega
  obtain ⟨w, x, hC, hQ, hx, hxb, _, hf⟩ := cohn_witness hb h hab hcb
  obtain ⟨w', y, hC', hQ', hy, hyb, hu', hf'⟩ := cohn_witness hb h' hab' hcb'
  rcases roots_alternatives ⟨a, c, h⟩ hp hp2 hm hbp hk hf hf' with hd | hs
  · have he := residue_eq hx.le hxb hy.le hyb hd
    subst y
    exact Or.inl (same_residue hC' hC hQ' hQ)
  · have hswap : IsGenMarkovTriple k c' b a' :=
      ⟨h'.2.2.1, h'.2.1, h'.1, by nlinarith only [h'.2.2.2]⟩
    obtain ⟨w'', z, hC'', hQ'', hz, hzb, hu'', _⟩ := cohn_witness hb hswap hcb' hab'
    have hsum := swapped_residues h' hu' hu''
    have hdiff : (b : ℤ) ∣ x - z := by
      convert dvd_sub hs hsum using 1; ring
    have he := residue_eq hx.le hxb hz.le hzb hdiff
    subst z
    have he' := same_residue hC'' hC hQ'' hQ
    exact Or.inr ⟨he'.2, he'.1⟩

private theorem tree_max (k : ℕ) (w : List Bool) :
    (genMarkovTree k w).1 ≤ (genMarkovTree k w).2.1 ∧
      (genMarkovTree k w).2.2 ≤ (genMarkovTree k w).2.1 := by
  induction w using List.reverseRecOn with
  | nil => rw [genMarkovTree_nil]; simp
  | append_singleton w d ih =>
    have ht := (genMarkovTree_isGenMarkovTriple_and_once k).1 w
    rw [genMarkovTree_append_singleton]
    generalize genMarkovTree k w = T at ih ht ⊢
    obtain ⟨a, b, c⟩ := T
    dsimp only at ih ht
    cases d
    · rw [genMarkovVieta_false]
      have hb : b ≤ (a ^ 2 + k * a * b + b ^ 2) / c := by
        apply (Nat.le_div_iff_mul_le ht.2.2.1).mpr
        calc
          b * c ≤ b * b := Nat.mul_le_mul_left b ih.2
          _ ≤ a ^ 2 + k * a * b + b ^ 2 := by
            nlinarith only [Nat.zero_le (a ^ 2), Nat.zero_le (k * a * b)]
      exact ⟨ih.1.trans hb, hb⟩
    · rw [genMarkovVieta_true]
      have hb : b ≤ (b ^ 2 + k * b * c + c ^ 2) / a := by
        apply (Nat.le_div_iff_mul_le ht.1).mpr
        calc
          b * a ≤ b * b := Nat.mul_le_mul_left b ih.1
          _ ≤ b ^ 2 + k * b * c + c ^ 2 := by
            nlinarith only [Nat.zero_le (c ^ 2), Nat.zero_le (k * b * c)]
      exact ⟨hb, ih.2.trans hb⟩

private theorem tree_entry (k : ℕ) (w : List Bool) (b : ℕ)
    (hb : b = (genMarkovTree k w).1 ∨ b = (genMarkovTree k w).2.1 ∨
      b = (genMarkovTree k w).2.2) : b = 1 ∨ ∃ v, b = (genMarkovTree k v).2.1 := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [genMarkovTree_nil] at hb
    rcases hb with hb | hb | hb
    · exact Or.inl hb
    · exact Or.inr ⟨[], by rw [genMarkovTree_nil]; exact hb⟩
    · exact Or.inl hb
  | append_singleton w d ih =>
    rcases hb with hb | hb | hb
    · rw [genMarkovTree_append_singleton] at hb
      cases d
      · exact ih (Or.inl hb)
      · exact Or.inr ⟨w, hb⟩
    · exact Or.inr ⟨w ++ [d], hb⟩
    · rw [genMarkovTree_append_singleton] at hb
      cases d
      · exact Or.inr ⟨w, hb⟩
      · exact ih (Or.inr (Or.inr hb))

private theorem maximal_witness {k b : ℕ} (hb : IsGenMarkovNumber k b) :
    ∃ a c, IsGenMarkovTriple k a b c ∧ a ≤ b ∧ c ≤ b := by
  by_cases hb1 : b = 1
  · subst b
    exact ⟨1, 1, isGenMarkovTriple_one_one_one k, le_rfl, le_rfl⟩
  obtain ⟨a, c, ht⟩ := hb
  have hbgt : 1 < b := by have := ht.2.1; omega
  by_cases hmax : a ≤ b ∧ c ≤ b
  · exact ⟨a, c, ht, hmax⟩
  have hex : ∃ w, b = (genMarkovTree k w).1 ∨ b = (genMarkovTree k w).2.2 := by
    rcases le_total a c with hac | hca
    · have hbc : b < c := by omega
      have hac' : a < c := lt_of_le_of_ne hac fun he => by
        have hc1 : c = 1 := (Nat.coprime_self c).mp (he ▸ ht.pairwise_coprime.2.2)
        omega
      have hperm : IsGenMarkovTriple k a c b :=
        ⟨ht.1, ht.2.2.1, ht.2.1, by nlinarith only [ht.2.2.2]⟩
      obtain ⟨w, hw, _⟩ := (genMarkovTree_isGenMarkovTriple_and_once k).2
        a c b hperm hac' hbc
      exact ⟨w, Or.inr (by rw [hw])⟩
    · have hba : b < a := by omega
      have hca' : c < a := lt_of_le_of_ne hca fun he => by
        have ha1 : a = 1 := (Nat.coprime_self a).mp (he ▸ ht.pairwise_coprime.2.2)
        omega
      have hperm : IsGenMarkovTriple k b a c :=
        ⟨ht.2.1, ht.1, ht.2.2.1, by nlinarith only [ht.2.2.2]⟩
      obtain ⟨w, hw, _⟩ := (genMarkovTree_isGenMarkovTriple_and_once k).2
        b a c hperm hba hca'
      exact ⟨w, Or.inl (by rw [hw])⟩
  obtain ⟨w, hw⟩ := hex
  have hentry := tree_entry k w b (hw.imp_right Or.inr)
  rcases hentry with hentry | ⟨v, hv⟩
  · exact (hb1 hentry).elim
  · refine ⟨(genMarkovTree k v).1, (genMarkovTree k v).2.2, ?_⟩
    rw [hv]
    exact ⟨(genMarkovTree_isGenMarkovTriple_and_once k).1 v, tree_max k v⟩

/-- **Uniqueness for odd prime powers $p^m$ and $2p^m$ with $p \nmid k^2 - 4$.** Let $k$ and $m$
be natural numbers with $m \ge 2$, and let $p$ be an odd prime that does not divide $k^2 - 4$ in
$\mathbb{Z}$. If $b$ is a $k$-generalized Markov number with $b = p^m$ or $b = 2p^m$, then $b$ is
the maximum of a unique $k$-generalized Markov triple up to order.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Theorem 4.10. -/
public theorem hasUniqueMaxGenMarkovTriple_odd_prime_pow {k b p m : ℕ}
    (hb : IsGenMarkovNumber k b) (hp : p.Prime) (hp2 : p ≠ 2) (hm : 2 ≤ m)
    (hbp : b = p ^ m ∨ b = 2 * p ^ m) (hk : ¬ (p : ℤ) ∣ (k : ℤ) ^ 2 - 4) :
    HasUniqueMaxGenMarkovTriple k b
    := by
  obtain ⟨a, c, h, hab, hcb⟩ := maximal_witness hb
  exact ⟨a, c, h, hab, hcb, maximal_unique h hab hcb hp hp2 hm hbp hk⟩

end

end MetaMathlibExt
