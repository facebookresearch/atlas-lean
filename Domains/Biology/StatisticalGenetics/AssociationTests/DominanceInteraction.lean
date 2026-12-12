/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Prod
public import MathlibExt.Probability.Distributions.ChiSquare
import Mathlib.Data.Fintype.BigOperators
import MathlibExt.Analysis.SpecialFunctions.SigmoidRatio

/-!
# Dominance and interaction logistic models for multiallelic loci

A reference allele removes one additive coefficient. Dominance adds a dosage-based
heterozygosity term for each allele; interaction instead adds a product for each distinct pair.
On diploid hard calls, collecting both endpoints of each pair recovers the dominance term.
-/

public noncomputable section

namespace WantedExt.Biology.DominanceInteractionWanted

open scoped BigOperators ENNReal

/-- At a locus with `m` alleles, a dosage assigns each allele a real number in `[0,2]`.
No integrality or total-dosage condition is imposed.

Sources: Lenz et al., doi:10.1038/ng.3379, Online Methods, equations (2)–(4). -/
abbrev Dosage (m : ℕ) := Fin m → Set.Icc (0 : ℝ) 2

/-- A pair of distinct alleles at a locus with `m` alleles, indexed once by `j < h`.

Sources: Lenz et al., doi:10.1038/ng.3379, Online Methods, equation (4). -/
abbrev AllelePair (m : ℕ) := {p : Fin m × Fin m // p.1 < p.2}

/-- The heterozygosity coding `1 - |1 - x|`, defined for real `x` and used on dosages in `[0,2]`.

Sources: Lenz et al., doi:10.1038/ng.3379, Online Methods, text following equation (3). -/
@[expose] def heterozygosity (x : ℝ) : ℝ := 1 - |1 - x|

/-- For real additive effect `a`, dominance effect `d` and dosage `x`, the allele's contribution
on the log-odds scale is `a * x + d * (1 - |1 - x|)`. The reference allele has `a = 0`.

Sources: Lenz et al., doi:10.1038/ng.3379, Online Methods, equation (3). -/
@[expose] def alleleContribution (a d x : ℝ) : ℝ := a * x + d * heterozygosity x

/-- Probability functions for the additive, dominance and interaction models on `m` alleles,
together with a positive-degree comparison rule. Each model takes an intercept, `m - 1`
nonreference additive coefficients and a common covariate offset. For `m > 0`, the last index
is the reference. The defining model equations are imposed by `dominanceAndInteractionModels`.

Sources: Lenz et al., doi:10.1038/ng.3379, Online Methods, equations (2)–(4). -/
structure LocusModels (m : ℕ) where
  /-- Given an intercept, the nonreference additive coefficients, an offset and a dosage vector,
  return a probability strictly between zero and one.

Sources: Lenz et al., doi:10.1038/ng.3379, Online Methods, equation (2). -/
  additive : ℝ → (Fin (m - 1) → ℝ) → ℝ → Dosage m → Set.Ioo (0 : ℝ) 1
  /-- Given an intercept, the nonreference additive coefficients, one dominance coefficient per
  allele, an offset and a dosage vector, return a probability strictly between zero and one.

Sources: Lenz et al., doi:10.1038/ng.3379, Online Methods, equation (3). -/
  dominance : ℝ → (Fin (m - 1) → ℝ) → (Fin m → ℝ) → ℝ → Dosage m → Set.Ioo (0 : ℝ) 1
  /-- Given an intercept, the nonreference additive coefficients, one interaction coefficient per
  distinct unordered pair, an offset and a dosage vector, return a probability in `(0,1)`.

Sources: Lenz et al., doi:10.1038/ng.3379, Online Methods, equation (4). -/
  interaction : ℝ → (Fin (m - 1) → ℝ) → (AllelePair m → ℝ) → ℝ → Dosage m → Set.Ioo (0 : ℝ) 1
  /-- At positive degrees of freedom `k`, assign an extended nonnegative real to the reduced
  and full log likelihoods, in that order.

Sources: Lenz et al., doi:10.1038/ng.3379, Online Methods, deviance comparisons. -/
  calibration : (k : ℕ) → 0 < k → ℝ → ℝ → ℝ≥0∞

private def logistic (t : ℝ) : Set.Ioo (0 : ℝ) 1 :=
  ⟨Real.sigmoid t, Real.sigmoid_pos t, Real.sigmoid_lt_one t⟩

private theorem logOdds_logistic (t : ℝ) :
    Real.log ((logistic t : ℝ) / (1 - logistic t)) = t := by
  change Real.log (Real.sigmoid t / (1 - Real.sigmoid t)) = t
  rw [← Real.sigmoid_neg, Real.sigmoid_div_sigmoid_neg, Real.log_exp]

private def models (m : ℕ) : LocusModels m where
  additive θ a C x := logistic (θ + (∑ j, a j * x (j.castLE (Nat.sub_le m 1))) + C)
  dominance θ a d C x := logistic (θ + (∑ j, a j * x (j.castLE (Nat.sub_le m 1))) +
    (∑ j, d j * heterozygosity (x j)) + C)
  interaction θ a φ C x := logistic (θ + (∑ j, a j * x (j.castLE (Nat.sub_le m 1))) +
    (∑ p, φ p * (x p.val.1 : ℝ) * (x p.val.2 : ℝ)) + C)
  calibration k _ ℓ₀ ℓ₁ := ProbabilityTheory.chiSquareSurvival k (-2 * (ℓ₀ - ℓ₁))

private theorem sum_pairs {m : ℕ} (f : Fin m → Fin m → ℝ) :
    (∑ p : AllelePair m, f p.val.1 p.val.2) = ∑ i, ∑ j, if i < j then f i j else 0 := by
  let s := Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)
  have hs (p : Fin m × Fin m) : p ∈ s ↔ p.1 < p.2 := by simp [s]
  rw [← Finset.sum_subtype s hs (fun p => f p.1 p.2)]
  dsimp only [s]
  rw [Finset.sum_filter, Fintype.sum_prod_type]

private theorem pair_effects {m : ℕ} (d : Fin m → ℝ) (x : Dosage m)
    (hard : ∀ j, (x j : ℝ) = 0 ∨ (x j : ℝ) = 1 ∨ (x j : ℝ) = 2)
    (total : (∑ j, (x j : ℝ)) = 2) :
    (∑ p : AllelePair m, (d p.val.1 + d p.val.2) * (x p.val.1 : ℝ) * (x p.val.2 : ℝ)) =
      ∑ i, d i * heterozygosity (x i) := by
  let u (i j : Fin m) := d i * (x i : ℝ) * (x j : ℝ)
  have offDiag (i j : Fin m) :
      (if i < j then u i j else 0) + (if j < i then u i j else 0) =
        if i = j then 0 else u i j := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.not_gt, h.ne]
    · simp
    · simp [h, h.not_gt, h.ne']
  have row (i : Fin m) : (∑ j, if i = j then 0 else u i j) = d i * heterozygosity (x i) := by
    calc
      _ = ∑ j, (u i j - if i = j then u i i else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : i = j <;> simp [h]
      _ = d i * (x i : ℝ) * 2 - d i * x i * x i := by
        simp [Finset.sum_sub_distrib, u, ← Finset.mul_sum, total]
      _ = _ := by
        rcases hard i with h | h | h <;> rw [h] <;> norm_num [heterozygosity]
        ring
  calc
    _ = ∑ p : AllelePair m, (u p.val.1 p.val.2 + u p.val.2 p.val.1) := by
      apply Finset.sum_congr rfl
      intro p _
      dsimp [u]
      ring
    _ = (∑ i, ∑ j, if i < j then u i j else 0) + (∑ i, ∑ j, if j < i then u i j else 0) := by
      rw [Finset.sum_add_distrib, sum_pairs u, sum_pairs (fun i j => u j i)]
      congr 1
      exact Finset.sum_comm
    _ = ∑ i, ∑ j, if i = j then 0 else u i j := by simp only [← Finset.sum_add_distrib, offDiag]
    _ = _ := Finset.sum_congr rfl fun i _ => row i

/-- At a locus with `m > 0` alleles, construct three probabilities in `(0,1)`. With intercept
`θ`, offset `C`, allele dosages `x` in `[0,2]` and the last allele as reference, their log odds
are `θ + A + C`, `θ + A + D + C`, and `θ + A + I + C`. Here `A = ∑ aⱼ xⱼ` omits the reference,
`D = ∑ dⱼ (1 - |1 - xⱼ|)` includes every allele, and `I = ∑_{j<h} φⱼₕ xⱼ xₕ` counts each pair once.
The dominance model with all `dⱼ = 0` is additive. For hard calls in `{0,1,2}` summing to two,
setting `φⱼₕ = dⱼ + dₕ` recovers dominance. The heterozygosity coding is one exactly at dosage
one; the per-allele log-odds contributions at dosages one and two are `a + d` and `2a`.
There are `m(m-1)/2` pairs. The successive nominal coefficient-count differences are `m` and
`m(m-1)/2 - m` as integers. For positive `k`, the comparison rule returns the chi-square upper
tail with `k` degrees of freedom at `-2(ℓ₀ - ℓ₁)`, not an exact finite-sample distribution claim.

Sources: T. L. Lenz et al., *Nature Genetics* 47 (2015), 1085–1090, Online Methods,
equations (2)–(4), https://doi.org/10.1038/ng.3379. The hard-call nesting identity is
derived here from equations (3) and (4). -/
def dominanceAndInteractionModels (m : ℕ) (hm : 0 < m) :
    {M : LocusModels m //
      (∀ (θ : ℝ) (a : Fin (m - 1) → ℝ) (C : ℝ) (x : Dosage m),
        Real.log ((M.additive θ a C x : ℝ) / (1 - M.additive θ a C x)) =
          θ + (∑ j, a j * (x (j.castLE (Nat.sub_le m 1)) : ℝ)) + C) ∧
      (∀ (θ : ℝ) (a : Fin (m - 1) → ℝ) (d : Fin m → ℝ) (C : ℝ) (x : Dosage m),
        Real.log ((M.dominance θ a d C x : ℝ) / (1 - M.dominance θ a d C x)) =
          θ + (∑ j, a j * (x (j.castLE (Nat.sub_le m 1)) : ℝ)) +
            (∑ j, d j * heterozygosity (x j)) + C) ∧
      (∀ (θ : ℝ) (a : Fin (m - 1) → ℝ) (φ : AllelePair m → ℝ) (C : ℝ) (x : Dosage m),
        Real.log ((M.interaction θ a φ C x : ℝ) / (1 - M.interaction θ a φ C x)) =
          θ + (∑ j, a j * (x (j.castLE (Nat.sub_le m 1)) : ℝ)) +
            (∑ p, φ p * (x p.val.1 : ℝ) * (x p.val.2 : ℝ)) + C) ∧
      (∀ (θ : ℝ) (a : Fin (m - 1) → ℝ) (C : ℝ) (x : Dosage m),
        M.dominance θ a (fun _ => 0) C x = M.additive θ a C x) ∧
      (∀ (θ : ℝ) (a : Fin (m - 1) → ℝ) (d : Fin m → ℝ) (C : ℝ) (x : Dosage m),
        (∀ j, (x j : ℝ) = 0 ∨ (x j : ℝ) = 1 ∨ (x j : ℝ) = 2) →
        (∑ j, (x j : ℝ)) = 2 →
        M.interaction θ a (fun p => d p.val.1 + d p.val.2) C x = M.dominance θ a d C x) ∧
      (∀ x : Set.Icc (0 : ℝ) 2, heterozygosity x = 1 ↔ (x : ℝ) = 1) ∧
      (∀ a d : ℝ, alleleContribution a d 1 = a + d ∧ alleleContribution a d 2 = 2 * a) ∧
      Fintype.card (AllelePair m) = m * (m - 1) / 2 ∧
      ((Fintype.card (Fin (m - 1)) + Fintype.card (Fin m) : ℕ) : ℤ) -
          Fintype.card (Fin (m - 1)) = (m : ℤ) ∧
      ((Fintype.card (Fin (m - 1)) + Fintype.card (AllelePair m) : ℕ) : ℤ) -
          (Fintype.card (Fin (m - 1)) + Fintype.card (Fin m) : ℕ) =
        (m : ℤ) * (m - 1) / 2 - m ∧
      (∀ (k : ℕ) (hk : 0 < k) (ℓ₀ ℓ₁ : ℝ),
        M.calibration k hk ℓ₀ ℓ₁ = ProbabilityTheory.chiSquareSurvival k (-2 * (ℓ₀ - ℓ₁)))} := by
  have pairs : Fintype.card (AllelePair m) = m * (m - 1) / 2 := by
    change Fintype.card {p : Fin m × Fin m // p.1 < p.2} = _
    rw [Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin,
      Nat.choose_two_right]
  refine ⟨models m, (fun _ _ _ _ => logOdds_logistic _), (fun _ _ _ _ _ => logOdds_logistic _),
    (fun _ _ _ _ _ => logOdds_logistic _), ?_, ?_, ?_, ?_, pairs, ?_, ?_, fun _ _ _ _ => rfl⟩
  · intros
    simp [models]
  · intro θ a d C x hard total
    simp only [models, pair_effects d x hard total]
  · intro x
    change 1 - |1 - (x : ℝ)| = 1 ↔ (x : ℝ) = 1
    rw [sub_eq_self, abs_eq_zero, sub_eq_zero, eq_comm]
  · intro a d
    constructor
    · norm_num [alleleContribution, heterozygosity]
    · norm_num [alleleContribution, heterozygosity]
      ring
  · simp
  · simp only [pairs, Fintype.card_fin, Nat.cast_add, Int.natCast_ediv, Nat.cast_mul,
      Nat.cast_sub hm, Nat.cast_one, Nat.cast_ofNat]
    omega

end WantedExt.Biology.DominanceInteractionWanted
