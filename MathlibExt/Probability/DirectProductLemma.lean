/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.TotalVariationProduct
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
import Mathlib.Probability.Independence.Basic
import MathlibExt.Probability.HoeffdingBounded

/-!
# The direct product lemma for total variation distance

For probability measures `μ` and `ν` on a measurable space, with total variation distance
`δ = TV(μ, ν) = sup_B |μ(B) - ν(B)|` (`totalVariationDist`), and every `k : ℕ`, the products of `k`
copies satisfy

`1 - 2 exp(-k δ² / 2) ≤ TV(μ^⊗k, ν^⊗k) ≤ k δ`

(`direct_product_lemma`), where `μ^⊗k = Measure.pi fun _ : Fin k => μ` is the law of `k`
independent samples of `μ`.

## Implementation notes

The upper bound is `totalVariationDist_pi_le`. For the lower bound, a Hahn set `s` of `μ` and `ν`
(`ν ≤ μ` on its complement and `μ ≤ ν` on it) satisfies `ν(s) - μ(s) = δ`. The indicators of
`ωᵢ ∈ s` are independent with values in `[0, 1]` under both products (`iIndepFun_pi`), with means
`μ(s)` and `ν(s)`. Hoeffding's inequality (`measureReal_avg_sub_ge_le` and
`measureReal_avg_sub_le_neg_le`) bounds by `exp(-k δ² / 2)` the probability under `μ^⊗k` that the
fraction of coordinates in `s` exceeds the midpoint `μ(s) + δ / 2`, and the probability under
`ν^⊗k` that it does not, so the set of samples above the midpoint has
`ν^⊗k(T) - μ^⊗k(T) ≥ 1 - 2 exp(-k δ² / 2)`. For `k = 0` the lower bound is `-1`.

## References

* A. Sahai and S. Vadhan, *A complete problem for statistical zero knowledge*, J. ACM 50 (2003)
  196–249: Lemma 3.4 (Direct Product Lemma) and its proof, pp. 209–210.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open MathlibExt.Probability.TotalVariationDistance
open MathlibExt.InformationTheory.MeasurePinsker
  (abs_sub_le_totalVariationDist totalVariationDist_eq_of_isHahnDecomposition)
open MathlibExt.InformationTheory.TotalVariationProduct (totalVariationDist_pi_le)

namespace MathlibExt.Probability.DirectProductLemma

variable {Ω : Type*} [MeasurableSpace Ω]

-- The lower bound, by a counting test on a Hahn set and Hoeffding's inequality.
private theorem one_sub_two_mul_exp_le_totalVariationDist_pi (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (k : ℕ) :
    1 - 2 * exp (-(k * totalVariationDist μ ν ^ 2) / 2) ≤
      totalVariationDist (Measure.pi fun _ : Fin k => μ) (Measure.pi fun _ : Fin k => ν) := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  have hsm := hs.measurableSet
  have hδ : totalVariationDist μ ν = ν.real s - μ.real s :=
    totalVariationDist_eq_of_isHahnDecomposition hs
  have hδ0 : 0 ≤ totalVariationDist μ ν := totalVariationDist_nonneg
  set δ := totalVariationDist μ ν with hδdef
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h0 := totalVariationDist_nonneg (μ := Measure.pi fun _ : Fin 0 => μ)
      (ν := Measure.pi fun _ : Fin 0 => ν)
    simp only [CharP.cast_eq_zero, zero_mul, neg_zero, zero_div, exp_zero]
    linarith
  set P := Measure.pi fun _ : Fin k => μ with hP
  set Q := Measure.pi fun _ : Fin k => ν with hQ
  -- The indicator of the event that coordinate `i` lies in `s`.
  set Z : Fin k → (Fin k → Ω) → ℝ := fun i ω => s.indicator 1 (ω i) with hZ
  have hind_meas : Measurable (s.indicator (1 : Ω → ℝ)) := measurable_one.indicator hsm
  have hZmeas : ∀ i, Measurable (Z i) := fun i => hind_meas.comp (measurable_pi_apply i)
  have hZrange : ∀ (R : Measure (Fin k → Ω)) (i : Fin k), ∀ᵐ ω ∂R, Z i ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro R i
    refine Filter.Eventually.of_forall fun ω => ?_
    by_cases h : ω i ∈ s
    · simp [hZ, h]
    · simp [hZ, h]
  have hindP : iIndepFun Z P :=
    iIndepFun_pi (μ := fun _ : Fin k => μ) (X := fun _ => s.indicator (1 : Ω → ℝ))
      (fun _ => hind_meas.aemeasurable)
  have hindQ : iIndepFun Z Q :=
    iIndepFun_pi (μ := fun _ : Fin k => ν) (X := fun _ => s.indicator (1 : Ω → ℝ))
      (fun _ => hind_meas.aemeasurable)
  -- The means of the indicators, and of their average.
  have hmean : ∀ (m : Measure Ω) [IsProbabilityMeasure m] (i : Fin k),
      ∫ ω, Z i ω ∂(Measure.pi fun _ : Fin k => m) = m.real s := by
    intro m _ i
    simp only [hZ]
    rw [integral_comp_eval (μ := fun _ : Fin k => m) hind_meas.aestronglyMeasurable,
      integral_indicator_one hsm]
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have havg : ∀ (m : Measure Ω) [IsProbabilityMeasure m],
      (1 / k : ℝ) * ∑ i, ∫ ω, Z i ω ∂(Measure.pi fun _ : Fin k => m) = m.real s := by
    intro m _
    simp only [hmean m, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  -- The test: more than the midpoint `μ(s) + δ / 2` of the coordinates lie in `s`.
  set T : Set (Fin k → Ω) := {ω | μ.real s + δ / 2 < (1 / k : ℝ) * ∑ i, Z i ω} with hT
  have hTm : MeasurableSet T :=
    measurableSet_lt measurable_const
      (measurable_const.mul (Finset.measurable_sum _ fun i _ => hZmeas i))
  have hexp : exp (-2 * k * (δ / 2) ^ 2 / (1 - 0) ^ 2) = exp (-(k * δ ^ 2) / 2) := by
    congr 1
    ring
  -- Under `μ^⊗k` the test fires with probability at most `exp(-k δ² / 2)`.
  have hPT : P.real T ≤ exp (-(k * δ ^ 2) / 2) := by
    have h := HoeffdingBounded.measureReal_avg_sub_ge_le hindP (fun i => (hZmeas i).aemeasurable)
      (hZrange P) (t := δ / 2) (by positivity)
    rw [hexp] at h
    refine le_trans (measureReal_mono fun ω hω => ?_) h
    simp only [hT, Set.mem_ofPred_eq] at hω ⊢
    rw [hP, havg μ]
    linarith
  -- Under `ν^⊗k` it fails with probability at most `exp(-k δ² / 2)`.
  have hQT : Q.real Tᶜ ≤ exp (-(k * δ ^ 2) / 2) := by
    have h := HoeffdingBounded.measureReal_avg_sub_le_neg_le hindQ
      (fun i => (hZmeas i).aemeasurable) (hZrange Q) (t := δ / 2) (by positivity)
    rw [hexp] at h
    refine le_trans (measureReal_mono fun ω hω => ?_) h
    simp only [hT, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω
    simp only [Set.mem_ofPred_eq]
    rw [hQ, havg ν]
    linarith
  have habs := abs_sub_le_totalVariationDist (μ := P) (ν := Q) hTm
  have hQc : Q.real Tᶜ = 1 - Q.real T := probReal_compl_eq_one_sub hTm
  have hle : Q.real T - P.real T ≤ |P.real T - Q.real T| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  linarith

/-- **Direct product lemma for total variation distance.** For probability measures `μ` and `ν` on
a measurable space, with total variation distance `δ = TV(μ, ν)`, and every `k : ℕ`, the products
`μ^⊗k` and `ν^⊗k` of `k` copies (`Measure.pi fun _ : Fin k => μ`, the law of `k` independent
samples) satisfy

`1 - 2 exp(-k δ² / 2) ≤ TV(μ^⊗k, ν^⊗k) ≤ k δ`.

Source: A. Sahai and S. Vadhan, *A complete problem for statistical zero knowledge*, J. ACM 50
(2003) 196–249 (Lemma 3.4, Direct Product Lemma: for distributions `X` and `Y` with
`‖X − Y‖ = ε`, `kε ≥ ‖⊗ᵏX − ⊗ᵏY‖ ≥ 1 − 2 exp(−kε²/2)` for all `k`, stated there for
distributions on a discrete set); derived here: the form for probability measures on an arbitrary
measurable space. The proof follows theirs, with a Hahn set as their set `S` and Hoeffding's
inequality as their Chernoff bound. -/
theorem direct_product_lemma (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (k : ℕ) :
    1 - 2 * exp (-(k * totalVariationDist μ ν ^ 2) / 2) ≤
        totalVariationDist (Measure.pi fun _ : Fin k => μ) (Measure.pi fun _ : Fin k => ν) ∧
      totalVariationDist (Measure.pi fun _ : Fin k => μ) (Measure.pi fun _ : Fin k => ν) ≤
        k * totalVariationDist μ ν := by
  refine ⟨one_sub_two_mul_exp_le_totalVariationDist_pi μ ν k, ?_⟩
  refine (totalVariationDist_pi_le _ _).trans_eq ?_
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end MathlibExt.Probability.DirectProductLemma
