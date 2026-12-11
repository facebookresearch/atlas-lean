/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.ClassNumber
import MathlibExt.NumberTheory.NumberField.QuadraticOrderFormClasses
import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
import MathlibExt.NumberTheory.QuadraticForms.ReducedFormsFundamentalCard
import MathlibExt.NumberTheory.QuadraticForms.UniqueReducedFormInClass

/-!
# Rabinowitsch's prime-value criterion

Reduced forms of discriminant $1-4n$ detect composite values of $k^2+k+n$. A nonprincipal
reduced form gives a factorization into its outer coefficients, while a small prime divisor
of a composite value occurs as the leading coefficient of a positive form.

## References

* M. Baker, *Algebraic Number Theory Course Notes*, rev. February 23, 2022, Chapter 3 §3,
  Exercise 8, p. 84, <https://sites.google.com/view/mattbakermath/publications>.
-/

namespace NumberField

open Module MetaMathlibExt BinaryQuadraticForm

variable {K : Type*} [Field K] [NumberField K]

private theorem classNumber_eq_gauss_of_discr_neg (hK : finrank ℚ K = 2) (hD : discr K < 0) :
    classNumber K = gaussClassNumber (discr K) := by
  obtain ⟨δ, hδ⟩ := exists_sq_eq_discr hK
  let σ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  let s : ℂ := Complex.I * (Real.sqrt |(discr K : ℝ)| : ℂ)
  have hs : s ^ 2 = (discr K : ℂ) := by
    have hr : (Real.sqrt |(discr K : ℝ)|) ^ 2 = -(discr K : ℝ) := by
      rw [Real.sq_sqrt (abs_nonneg _), abs_of_neg (by exact_mod_cast hD)]
    simp only [s, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, hr, Complex.ofReal_neg,
      Complex.ofReal_intCast, neg_mul, one_mul, neg_neg]
  have hσ : σ δ ^ 2 = s ^ 2 := by rw [hs, ← map_pow, hδ, map_intCast]
  obtain ⟨γ, hγ, hpos⟩ : ∃ γ : K, γ ^ 2 = discr K ∧ σ γ = s := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hσ with h | h
    · exact ⟨δ, hδ, h⟩
    · exact ⟨-δ, by simpa using hδ, by simp [h]⟩
  rw [classNumber, ← Nat.card_eq_fintype_card]
  exact natCard_classGroup_integralClosure_eq_gaussClassNumber hD σ hγ hpos
    (mem_integralClosure_iff_of_sq_eq_discr hK hγ)



private lemma principal_excludes_small {n q : ℕ} (hn : 3 ≤ n) (hq : q.Prime) (hlt : q < n)
    (x y : ℤ) : (q : ℤ) ≠ x ^ 2 + x * y + n * y ^ 2 := by
  intro h
  by_cases hy : y = 0
  · rw [hy] at h; simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at h
    apply hq.not_isSquare
    refine ⟨x.natAbs, ?_⟩
    have := congrArg Int.natAbs h; simpa [sq, Int.natAbs_mul] using this
  · have hh : 1 ≤ y ^ 2 := by have := sq_pos_of_ne_zero hy; omega
    have hnn : (1 : ℤ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hlt' : (q : ℤ) < n := by exact_mod_cast hlt
    nlinarith [sq_nonneg (2 * x + y),
      mul_nonneg (by omega : 0 ≤ 4 * (n : ℤ) - 1) (show 0 ≤ y ^ 2 - 1 by omega)]

private lemma forms_criterion (n : ℕ) (hn : 3 ≤ n)
    (hf : ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant
      (1 - 4 * (n : ℤ))) : gaussClassNumber (1 - 4 * (n : ℤ)) = 1 ↔
      ∀ k : ℕ, k ≤ n - 2 → (k ^ 2 + k + n).Prime := by
  let D := 1 - 4 * (n : ℤ)
  let U : ℤ × ℤ × ℤ := (1, 1, n)
  have hU : U ∈ reducedFormsOfDiscriminant D := by
    apply GaussClassNumberTotient.mem_reducedForms.mpr
    simp only [U, D, IsGaussReduced_iff, discrim, one_pow, abs_one]
    exact ⟨⟨by decide, by omega, le_rfl, by omega, fun _ ↦ by decide⟩, by ring⟩
  rw [← card_reducedFormsOfDiscriminant_of_isFundamental hf, Finset.card_eq_one_iff_existsUnique]
  constructor
  · intro H k hk; by_contra hc
    let v := k ^ 2 + k + n; let q := v.minFac
    have hq : q.Prime := Nat.minFac_prime (by dsimp [v]; omega)
    have hlt : q < n := by
      have hsq := Nat.minFac_sq_le_self (by dsimp [v]; omega : 0 < v) hc
      change q ^ 2 ≤ k ^ 2 + k + n at hsq
      by_contra! he; nlinarith [Nat.mul_le_mul (show k + 2 ≤ n by omega) (by omega : k + 2 ≤ n),
        Nat.mul_le_mul he he, Nat.mul_le_mul (show k + 2 ≤ n by omega) (show n ≤ q from he)]
    obtain ⟨t, ht⟩ := Nat.minFac_dvd v
    change k ^ 2 + k + n = q * t at ht
    let G : ℤ × ℤ × ℤ := (q, 2 * (k : ℤ) + 1, t)
    have hg : discrim G.1 G.2.1 G.2.2 = D := by
      have h : (k : ℤ) ^ 2 + k + n = (q : ℤ) * t := by exact_mod_cast ht
      dsimp [G, D, discrim]; linarith only [h]
    obtain ⟨g, he, hr⟩ := GaussClassNumberTotient.exists_reduced G
      (by change (0 : ℤ) < q; exact_mod_cast hq.pos) (hg ▸ hf.1)
    have hmem := GaussClassNumberTotient.mem_reducedForms.mpr ⟨hr, he.discrim_eq.trans hg⟩
    have hgu : g = U := H.unique hmem hU
    rw [hgu] at he
    obtain ⟨γ, hγ⟩ := he.symm
    apply principal_excludes_small hn hq hlt (γ 0 0) (γ 1 0)
    simpa [G, U, substitute] using congrArg Prod.fst hγ
  · intro H
    refine ⟨U, hU, ?_⟩
    rintro ⟨a, b, c⟩ hg
    obtain ⟨hr, he⟩ := GaussClassNumberTotient.mem_reducedForms.mp hg
    change IsGaussReduced a b c at hr
    change b ^ 2 - 4 * a * c = 1 - 4 * (n : ℤ) at he
    have ha := hr.pos; have hc := hr.le; have hab := hr.abs_le
    let B := |b|
    have hB : B ^ 2 = b ^ 2 := sq_abs b
    have ho : B % 2 = 1 := by
      have hh := Int.sq_emod_four B
      have he' : B ^ 2 = 1 + 4 * (a * c - (n : ℤ)) := by linarith [hB]
      omega
    let k := (B / 2).toNat
    have hk : B = 2 * (k : ℤ) + 1 := by have := abs_nonneg b; dsimp [k, B] at *; omega
    have hka : 2 * (k : ℤ) + 1 ≤ a := by omega
    have hbnd : k ≤ n - 2 := by
      by_contra! h; have hx : (n : ℤ) ≤ k + 1 := by omega
      nlinarith [mul_nonneg (show 0 ≤ a - B by omega) (show 0 ≤ a + B by omega),
        mul_nonneg ha.le (sub_nonneg.mpr hc), sq_nonneg (B - 1)]
    have hz : (k : ℤ) ^ 2 + k + n = a * c := by nlinarith [hk ▸ hB]
    have heq : k ^ 2 + k + n = a.toNat * c.toNat := by
      zify; rw [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg (ha.le.trans hc)]; exact hz
    have hp := H k hbnd
    have hdiv := hp.eq_one_or_self_of_dvd a.toNat ⟨c.toNat, heq⟩
    have h1 : a = 1 := by
      rcases hdiv with h | h; · omega
      have h' : a = (k : ℤ) ^ 2 + k + n := by
        have hc' := congrArg (fun j : ℕ ↦ (j : ℤ)) h
        simpa [Int.toNat_of_nonneg ha.le] using hc'
      by_contra hne; have : 1 < c := by omega
      nlinarith [mul_pos ha (by omega : 0 < c - 1)]
    have hpB : B = 1 := by omega
    have hsign := hr.boundary (Or.inl (show |b| = a from hpB.trans h1.symm))
    have hb : b = 1 := by dsimp [B] at hpB; rw [abs_of_nonneg hsign] at hpB; exact hpB
    have hc' : c = n := by rw [h1, hb] at he; linarith
    simp [U, h1, hb, hc']

/-- **Rabinowitsch's criterion.** For $p=4n-1\ge11$ prime, the quadratic field of radicand
$-p$ has class number one if and only if $k^2+k+n$ is prime for every $0\le k\le n-2$.

Source: posed as an exercise in M. Baker, *Algebraic Number Theory Course Notes*, rev. February 23,
2022, Chapter 3
§3, Exercise 8(a), p. 84, <https://sites.google.com/view/mattbakermath/publications>.
The reduced-form proof is derived here. -/
public theorem rabinowitsch_prime_values (hK : finrank ℚ K = 2) {p n : ℕ} (hp : p.Prime)
    (hn : 3 ≤ n) (hpn : p + 1 = 4 * n) {θ : K} (hθ : θ ^ 2 = -(p : K)) :
    classNumber K = 1 ↔ ∀ k : ℕ, k ≤ n - 2 → (k ^ 2 + k + n).Prime := by
  have hs : Squarefree (-(p : ℤ)) := by rw [← Int.squarefree_natAbs]; simpa using hp.squarefree
  have hd : -(p : ℤ) = 1 - 4 * (n : ℤ) := by omega
  have hD : discr K = -(p : ℤ) := by
    rw [discr_eq_of_sq_eq hK (m := -(p : ℤ)) (by simpa using hθ) hs (by omega)]
    simp [show -(p : ℤ)%4 = 1 by omega]
  rw [classNumber_eq_gauss_of_discr_neg hK (by omega), hD, hd]
  exact forms_criterion n hn ⟨by omega, Or.inl ⟨hd ▸ hs, by omega⟩⟩

end NumberField
