/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleDominatingSeriesExpansion
public import MathlibExt.NumberTheory.QuadraticForms.ReducedFormsFundamentalCard
public import MathlibExt.NumberTheory.QuadraticForms.ReducedFormBounds

/-!
# Small coefficients of the reduced-forms series and the class number

For a fundamental discriminant `D < 0` with `D ≠ -4` and `Q = Q_{|D|}^{réd}`, the coefficients `b_n`
of `B(s) = ∑_{q ∈ Q} (a(q)^{-s} + ∑_{(m, k), k ≥ 1, gcd(m, k) = 1} q(m, k)^{-s})` satisfy
`∑_{n ≤ √|D|/2} b_n ≤ h(D)`.

## Proof

For `k ≥ 1`, `q(m, k) ≥ c > √|D|/2` (`BinaryQuadraticForm.IsGaussReduced.le_eval_of_ne_zero`,
`BinaryQuadraticForm.IsGaussReduced.sqrt_discr_div_two_lt_of_isFundamentalDiscriminant`), so only
the terms `a(q)^{-s}` contribute below `√|D|/2`, and there are at most `|Q| = h(D)` of them
(`MetaMathlibExt.card_reducedFormsOfDiscriminant_of_isFundamental`).
-/

@[expose] public section

namespace MetaMathlibExt

open BinaryQuadraticForm

namespace OesterleSmallCoefficientSum

-- No coprime pair with `k ≥ 1` takes a value `n < c` on a reduced form.
private theorem card_eq_zero {q : ℤ × ℤ × ℤ} (hq : IsGaussReduced q.1 q.2.1 q.2.2) {n : ℕ}
    (hn : (n : ℤ) < q.2.2) :
    Nat.card {p : ℤ × ℤ // 0 < p.2 ∧ IsCoprime p.1 p.2 ∧ binaryFormValue q p.1 p.2 = n} = 0 := by
  rw [Nat.card_eq_zero]
  left
  refine ⟨fun ⟨p, hp, _, hv⟩ => ?_⟩
  have h := hq.le_eval_of_ne_zero (m := p.1) (n := p.2) hp.ne'
  unfold binaryFormValue at hv
  omega

end OesterleSmallCoefficientSum

open OesterleSmallCoefficientSum

/-- **Small coefficients of the reduced-forms series and the class number.** Let `D < 0` be a
fundamental discriminant with `D ≠ -4`, let `Q = Q_{|D|}^{réd}` be the set of Gauss-reduced forms
of discriminant `D` (`reducedFormsOfDiscriminant D`), and let `b_n` be the coefficients of
$$B(s) = \sum_{q \in Q}\Bigl(a(q)^{-s} + \sum_{(m, k) \in \mathbb{Z} \times \mathbb{Z}_{\ge 1},\
  \gcd(m, k) = 1} q(m, k)^{-s}\Bigr)$$
(`MetaMathlibExt.reducedFormsCoeffs`). Then for every natural number `N ≤ √|D|/2`,
$$\sum_{n \le N} b_n \le h(D),$$
where `h(D)` is the Gauss class number. When `B(s) = ζ_K(s)/ζ(2s)` (Oesterlé's (1.3.2)), this is his
`∑_{n ≤ √d/2} ν_n ≤ h`.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §1.4 b) (p. 312). -/
theorem sum_reducedFormsCoeffs_le_gaussClassNumber {D : ℤ}
    (hD : ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant D)
    (h4 : D ≠ -4) {N : ℕ} (hN : (N : ℝ) ≤ √|(D : ℝ)| / 2) :
    ∑ n ∈ Finset.range (N + 1), reducedFormsCoeffs (reducedFormsOfDiscriminant D) n ≤
      gaussClassNumber D := by
  set R := reducedFormsOfDiscriminant D with hRdef
  -- Every reduced form has `c > √|D|/2 ≥ N`.
  have hc : ∀ q ∈ R, ∀ n ∈ Finset.range (N + 1), (n : ℤ) < q.2.2 := by
    intro q hq n hn
    obtain ⟨hr, hdisc⟩ := GaussClassNumberTotient.mem_reducedForms.1 hq
    have hf : IsFundamentalDiscriminant (q.2.1 ^ 2 - 4 * q.1 * q.2.2) := by
      have := hD.2
      rwa [← hdisc] at this
    have hne : 4 * q.1 * q.2.2 - q.2.1 ^ 2 ≠ 4 := by
      intro h
      apply h4
      rw [← hdisc]
      change q.2.1 ^ 2 - 4 * q.1 * q.2.2 = -4
      omega
    have hlt := hr.sqrt_discr_div_two_lt_of_isFundamentalDiscriminant hf hne
    have habs : |(D : ℝ)| = ((4 * q.1 * q.2.2 - q.2.1 ^ 2 : ℤ) : ℝ) := by
      rw [← hdisc]
      change |((q.2.1 ^ 2 - 4 * q.1 * q.2.2 : ℤ) : ℝ)| = _
      have hneg : q.2.1 ^ 2 - 4 * q.1 * q.2.2 < 0 := by
        have := hD.1
        rw [← hdisc] at this
        exact this
      rw [abs_of_neg (by exact_mod_cast hneg)]
      push_cast
      ring
    have hnN : (n : ℝ) ≤ N := by
      exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
    have : (n : ℝ) < q.2.2 := by
      rw [habs] at hN
      linarith
    exact_mod_cast this
  -- So only the first coefficients contribute.
  have hsum : ∑ n ∈ Finset.range (N + 1), reducedFormsCoeffs R n =
      ∑ n ∈ Finset.range (N + 1), reducedFormsFirstCoeffs R n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [reducedFormsCoeffs, add_eq_left]
    refine Finset.sum_eq_zero fun q hq => ?_
    rw [card_eq_zero (GaussClassNumberTotient.mem_reducedForms.1 hq).1 (hc q hq n hn)]
    simp
  rw [hsum, ← card_reducedFormsOfDiscriminant_of_isFundamental hD]
  simp only [reducedFormsFirstCoeffs]
  rw [Finset.sum_comm]
  calc ∑ q ∈ R, ∑ n ∈ Finset.range (N + 1), (if q.1 = (n : ℤ) then (1 : ℝ) else 0)
      ≤ ∑ q ∈ R, (1 : ℝ) := by
        refine Finset.sum_le_sum fun q _ => ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_one]
        have hcard :
            (Finset.filter (fun n : ℕ => q.1 = (n : ℤ)) (Finset.range (N + 1))).card ≤ 1 := by
          refine Finset.card_le_one.2 fun x hx y hy => ?_
          rw [Finset.mem_filter] at hx hy
          exact_mod_cast hx.2.symm.trans hy.2
        exact_mod_cast hcard
    _ = (R.card : ℝ) := by simp

/-- **Small coefficients of `ζ_K(s)/ζ(2s)` and the class number**, in reduced-form form. Let `-d`
be a fundamental discriminant with `d > 4`, let `Q_d^{réd}` be the set of Gauss-reduced forms of
discriminant `-d`, and let `b_n` be the coefficients of
$$B(s) = \sum_{q \in Q_d^{\mathrm{réd}}}\Bigl(a(q)^{-s} + \sum_{(m, k) \in \mathbb{Z} \times
  \mathbb{Z}_{\ge 1},\ \gcd(m, k) = 1} q(m, k)^{-s}\Bigr).$$
Then `Q_d^{réd}` has exactly `h(-d)` elements, `h(-d)` being the Gauss class number, and for every
natural number `N ≤ √d/2`, `∑_{n ≤ N} b_n ≤ h(-d)`. When `B(s) = ζ_K(s)/ζ(2s)` for
`K = ℚ(√-d)` (Oesterlé's (1.3.2)), the second statement is his `∑_{n ≤ √d/2} ν_n ≤ h`.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §1.3 and §1.4 b) (p. 312). -/
theorem oesterle_small_coefficients {d : ℤ} (hd : 4 < d)
    (hD : ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant (-d)) :
    (reducedFormsOfDiscriminant (-d)).card = gaussClassNumber (-d) ∧
      ∀ N : ℕ, (N : ℝ) ≤ √(d : ℝ) / 2 →
        ∑ n ∈ Finset.range (N + 1), reducedFormsCoeffs (reducedFormsOfDiscriminant (-d)) n ≤
          gaussClassNumber (-d) := by
  refine ⟨card_reducedFormsOfDiscriminant_of_isFundamental hD, fun N hN => ?_⟩
  refine sum_reducedFormsCoeffs_le_gaussClassNumber hD (by omega) ?_
  have habs : |((-d : ℤ) : ℝ)| = (d : ℝ) := by
    push_cast
    rw [abs_neg, abs_of_pos (by exact_mod_cast (by omega : (0 : ℤ) < d))]
  rwa [habs]

end MetaMathlibExt
