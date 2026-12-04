/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Causality.CausalIdentification

/-!
# The sib transmission/disequilibrium test (S-TDT)

The S-TDT compares affected and unaffected sibs within sibships when parental genotypes are
unknown. We model an affected set of size `a` as uniformly sampled from a sibship of size `t`.
For sib scores `x_j`, this module proves the null mean and variance of the sum of the scores
in the affected set. Both formulas hold for arbitrary real scores, including allele counts
in `{0, 1, 2}`.

Source: R. S. Spielman and W. J. Ewens, "A sibship test for linkage in the presence of
association: the sib transmission/disequilibrium test", Am. J. Hum. Genet. 62 (1998) 450–458.
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.SibTransmissionDisequilibriumWanted

open MathlibExt.Probability.Causality (randExp)

/-- The number of tested alleles carried by the sibs in `S`, the affected sibs. -/
def affectedAlleleCount {t : ℕ} (x : Fin t → ℝ) (S : Finset (Fin t)) : ℝ :=
  ∑ j ∈ S, x j

end WantedExt.Biology.StatisticalGenetics.SibTransmissionDisequilibriumWanted

namespace Domains.Biology.StatisticalGenetics.SibTransmissionDisequilibrium

open MathlibExt.Probability.Causality (randExp diffInMeans sampleMean)
open WantedExt.Biology.StatisticalGenetics.SibTransmissionDisequilibriumWanted (affectedAlleleCount)

/-- When all `t` sibs are affected, the only `t`-element subset is the whole sibship, so
`randExp t f = f univ`. -/
private lemma randExp_self {t : ℕ} (f : Finset (Fin t) → ℝ) : randExp t f = f Finset.univ := by
  have h := Finset.powersetCard_self (Finset.univ : Finset (Fin t))
  rw [Finset.card_univ, Fintype.card_fin] at h
  simp [randExp, h]

/-- For `a ≠ 0` and every `g : ℝ → ℝ`, `randExp a` takes the same value on `g` of the count
`affectedAlleleCount x` and on `g` of the difference in means
`diffInMeans (fun _ => 0) (fun j => a * x j)` (the two statistics agree on every `a`-element
set, as the proof shows). -/
private lemma randExp_comp_affectedAlleleCount {t a : ℕ} (ha : a ≠ 0) (x : Fin t → ℝ)
    (g : ℝ → ℝ) :
    randExp a (fun S => g (affectedAlleleCount x S)) =
      randExp a (fun S => g (diffInMeans (fun _ => 0) (fun j => a * x j) S)) := by
  have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  unfold randExp
  congr 1
  refine Finset.sum_congr rfl fun S hS => ?_
  simp only [diffInMeans, sampleMean, Finset.sum_const_zero, zero_div, sub_zero,
    ← Finset.mul_sum, (Finset.mem_powersetCard.mp hS).2, affectedAlleleCount]
  rw [mul_div_cancel_left₀ _ ha0]

end Domains.Biology.StatisticalGenetics.SibTransmissionDisequilibrium

namespace WantedExt.Biology.StatisticalGenetics.SibTransmissionDisequilibriumWanted

open MathlibExt.Probability.Causality (randExp ate diffInMeans popMean popVar sampleMean)
open Domains.Biology.StatisticalGenetics.SibTransmissionDisequilibrium

/-- **Null mean of the S-TDT count** (Spielman and Ewens 1998). Let a sibship have `t ≥ 1`
sibs, `a ≤ t` of them affected, and let `x_j ∈ ℝ` be the number of tested alleles of sib `j`.
If the set of affected sibs is uniformly distributed over the `a`-element subsets of the
sibship, the expected number of tested alleles among the affected sibs, `randExp a` of the count
(the average over all `a`-element subsets of the `t` sibs), is `a r / t`, where `r = ∑_j x_j`.

Source: Spielman and Ewens (1998). -/
public theorem randExp_affectedAlleleCount {t a : ℕ} (ht : 0 < t) (hat : a ≤ t)
    (x : Fin t → ℝ) :
    randExp a (affectedAlleleCount x) = a * (∑ j, x j) / t := by
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  by_cases ha : a = 0
  · subst a
    simp [randExp, affectedAlleleCount]
  rcases hat.eq_or_lt with rfl | hlt
  · rw [randExp_self, affectedAlleleCount, mul_div_cancel_left₀ _ ht']
  calc randExp a (affectedAlleleCount x)
      = randExp a (diffInMeans (fun _ => 0) (fun j => a * x j)) :=
        randExp_comp_affectedAlleleCount ha x id
    _ = ate (fun _ => 0) (fun j => a * x j) :=
        MathlibExt.Probability.Causality.randExp_diffInMeans _ _ (by omega) (by simpa using hlt)
    _ = _ := by simp only [ate, popMean, sub_zero, ← Finset.mul_sum, Fintype.card_fin]

/-- **Null variance of the S-TDT count** (Spielman and Ewens 1998). Let a sibship have `t ≥ 2`
sibs, `a ≤ t` of them affected and `u = t - a` unaffected, and let `x_j ∈ ℝ` be the number of
tested alleles of sib `j`, with `r = ∑_j x_j` and `s = ∑_j x_j²`. If the set of affected sibs
is uniformly distributed over the `a`-element subsets of the sibship, the variance of the
number of tested alleles among the affected sibs about its mean `a r / t`, that is `randExp a` of
the squared deviation, is
`a u (t s - r²) / (t² (t - 1))`.

Source: Spielman and Ewens (1998). -/
public theorem randExp_sq_sub_mean {t a : ℕ} (ht : 2 ≤ t) (hat : a ≤ t)
    (x : Fin t → ℝ) :
    randExp a (fun S => (affectedAlleleCount x S - a * (∑ j, x j) / t) ^ 2) =
      a * (t - a : ℕ) * (t * ∑ j, x j ^ 2 - (∑ j, x j) ^ 2) / ((t : ℝ) ^ 2 * (t - 1)) := by
  classical
  have htR : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (t : ℝ) ≠ 0 := by linarith
  by_cases ha : a = 0
  · subst a
    simp [randExp, affectedAlleleCount]
  by_cases hfull : a = t
  · subst a
    rw [randExp_self, affectedAlleleCount, mul_div_cancel_left₀ _ ht0]
    simp
  have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have ht1 : (t : ℝ) - 1 ≠ 0 := by linarith
  let y : Fin t → ℝ := fun j => a * x j
  have hmean : ate (fun _ => 0) y = a * (∑ j, x j) / t := by
    simp only [ate, popMean, sub_zero, y, ← Finset.mul_sum, Fintype.card_fin]
  have hvar := MathlibExt.Probability.Causality.randExp_sq_diffInMeans_sub_ate
    (fun _ => 0) y (n₁ := a) (by omega) (by simpa only [Fintype.card_fin] using
      (show a + 1 ≤ t by omega))
  simp only [sub_zero, Fintype.card_fin, hmean] at hvar
  calc
    _ = randExp a (fun S => (diffInMeans (fun _ => 0) y S - a * (∑ j, x j) / t) ^ 2) :=
      randExp_comp_affectedAlleleCount ha x fun m => (m - a * (∑ j, x j) / t) ^ 2
    _ = _ := by
      rw [hvar]
      have hzero : popVar (fun _ : Fin t => (0 : ℝ)) = 0 := by
        simp [popVar, popMean]
      have hpop : popVar y =
          ((∑ j, y j ^ 2) - (∑ j, y j) ^ 2 / t) / ((t : ℝ) - 1) := by
        simp only [popVar, popMean, Fintype.card_fin]
        congr 1
        simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc, ← Finset.mul_sum,
          ← Finset.sum_mul]
        field_simp [ht0]
        ring
      rw [hzero, zero_div, add_zero, hpop, Nat.cast_sub hat]
      simp only [y, mul_pow, ← Finset.mul_sum]
      field_simp [ha0, ht0, ht1]

end WantedExt.Biology.StatisticalGenetics.SibTransmissionDisequilibriumWanted
