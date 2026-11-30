/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleParameter
public import MathlibExt.NumberTheory.QuadraticForms.GenusTwoRank
public import MathlibExt.NumberTheory.ImaginaryQuadraticDiscriminant

/-!
# The largest prime divisor of `d` is at least Oesterlé's `U`

Part 3 of Oesterlé's Lemme 1: for a fundamental imaginary quadratic discriminant `-d` with
`d > 4`, the largest prime divisor of `d` is at least `U = (√d / 2)^{1/m}`
(`MetaMathlibExt.OesterleFundamentalIdentity.oesterleU_le_sup_primeFactors`).
-/

@[expose] public section

namespace MetaMathlibExt
namespace OesterleFundamentalIdentity

-- `d ≤ 4 ∏_{q ∣ d} q` for `-d` a fundamental discriminant.
private lemma le_four_mul_prod_primeFactors {D : ℤ}
    (hD : ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant D) :
    D.natAbs ≤ 4 * ∏ q ∈ D.natAbs.primeFactors, q := by
  rw [ImaginaryQuadraticDiscriminant.isFundamentalImaginaryQuadraticDiscriminant_iff] at hD
  obtain ⟨hneg, hfund⟩ := hD
  rcases hfund with ⟨hsq, -⟩ | ⟨m, rfl, hsq, -⟩
  · rw [Nat.prod_primeFactors_of_squarefree (Int.squarefree_natAbs.2 hsq)]
    omega
  · have hm0 : m ≠ 0 := by rintro rfl; simp at hneg
    have hnat : (4 * m).natAbs = 4 * m.natAbs := by rw [Int.natAbs_mul]; rfl
    rw [hnat]
    have hsub : m.natAbs.primeFactors ⊆ (4 * m.natAbs).primeFactors :=
      Nat.primeFactors_mono (Dvd.intro_left 4 rfl) (by omega)
    have hle : ∏ q ∈ m.natAbs.primeFactors, q ≤ ∏ q ∈ (4 * m.natAbs).primeFactors, q :=
      Finset.prod_le_prod_of_subset_of_one_le hsub fun q hq _ =>
        (Nat.prime_of_mem_primeFactors hq).one_lt.le
    rw [Nat.prod_primeFactors_of_squarefree (Int.squarefree_natAbs.2 hsq)] at hle
    omega

/-- **The largest prime divisor of `d` is at least `U`.** Let `D = -d` be a fundamental
imaginary quadratic discriminant with `d > 4`, let `h = h(D)` be its class number and
`U = (√d / 2)^{1/m}` Oesterlé's parameter (`oesterleU d h`). Then the largest prime divisor of
`d` is at least `U`.

With `T` the number of prime divisors of `d`, genus theory gives `2^{T-1} ∣ h`, hence `T ≤ 2m`;
since `d` or `d/4` is squarefree, `d/4 ≤ q^T ≤ q^{2m}` for the largest prime divisor `q`, and
`U^{2m} = d/4`.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.5, Lemme 1, part 3 (p. 318). -/
theorem oesterleU_le_sup_primeFactors {D : ℤ}
    (hD : ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant D)
    (hd : 4 < D.natAbs) :
    oesterleU D.natAbs (gaussClassNumber D) ≤ (D.natAbs.primeFactors.sup id : ℕ) := by
  set d := D.natAbs
  set h := gaussClassNumber D
  set T := d.primeFactors.card
  set Q := d.primeFactors.sup id
  have hd0 : d ≠ 0 := by omega
  -- `m ≥ 1`
  have hM1 : 1 ≤ oesterleM h := by
    unfold oesterleM
    split_ifs
    · norm_num
    · unfold oesterleMNat
      exact_mod_cast (Nat.find_spec (⟨h + 1, by omega, by nlinarith⟩ :
        ∃ m : ℕ, 1 ≤ m ∧ h ≤ 2 * (m ^ 2 + m))).1
  -- `T ≥ 1` and `Q ≥ 2`
  obtain ⟨q₀, hq₀⟩ : d.primeFactors.Nonempty := by
    rw [Nat.nonempty_primeFactors]; omega
  have hT1 : 1 ≤ T := Finset.card_pos.2 ⟨q₀, hq₀⟩
  have hQq : ∀ q ∈ d.primeFactors, q ≤ Q := fun q hq => Finset.le_sup (f := id) hq
  have hQ1 : (1 : ℝ) ≤ Q := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hq₀).one_lt.le.trans (hQq q₀ hq₀)
  -- `T ≤ 2m`
  have hT : (T : ℝ) ≤ 2 * oesterleM h := by
    have hv : T - 1 ≤ padicValNat 2 h :=
      card_primeFactors_sub_one_le_padicValNat_gaussClassNumber hD
    rcases Nat.eq_zero_or_pos h with h0 | hpos
    · have h00 : padicValNat 2 0 = 0 := by unfold padicValNat; simp
      rw [h0, h00] at hv
      have : (T : ℝ) ≤ 1 := by exact_mod_cast (show T ≤ 1 by omega)
      linarith
    · refine (oesterleM_spec hpos).2.2.2 T hT1 ?_
      exact Nat.le_of_dvd hpos (two_pow_dvd_gaussClassNumber hD)
  -- `d / 4 ≤ Q^T`
  have hdQ : (d : ℝ) / 4 ≤ (Q : ℝ) ^ (T : ℝ) := by
    rw [Real.rpow_natCast, div_le_iff₀ (by norm_num)]
    have h1 := le_four_mul_prod_primeFactors hD
    have h2 : ∏ q ∈ d.primeFactors, q ≤ Q ^ T := Finset.prod_le_pow_card _ _ _ hQq
    have : d ≤ Q ^ T * 4 :=
      h1.trans (by rw [mul_comm]; exact Nat.mul_le_mul_right 4 h2)
    exact_mod_cast this
  have hM0 : 0 < oesterleM h := by linarith
  have hs0 : 0 ≤ √(d : ℝ) / 2 := by positivity
  have hU0 : 0 ≤ oesterleU d h := by unfold oesterleU; positivity
  have hU2m : oesterleU d h ^ (2 * oesterleM h) = (d : ℝ) / 4 := by
    unfold oesterleU
    rw [← Real.rpow_mul hs0, show 1 / oesterleM h * (2 * oesterleM h) = (2 : ℕ) by
      field_simp; norm_num, Real.rpow_natCast, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    norm_num
  rw [← Real.rpow_le_rpow_iff hU0 (by positivity) (by linarith : 0 < 2 * oesterleM h), hU2m]
  exact hdQ.trans (Real.rpow_le_rpow_of_exponent_le hQ1 hT)

end OesterleFundamentalIdentity
end MetaMathlibExt
