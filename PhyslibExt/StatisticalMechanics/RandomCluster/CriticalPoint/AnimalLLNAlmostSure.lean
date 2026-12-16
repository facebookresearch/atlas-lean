/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Subadditive
public import Mathlib.Probability.ProductMeasure
public import MathlibExt.Dynamics.Ergodic.KingmanSigned.Filling

/-!
# Almost-sure law of large numbers for one-dimensional animals

The almost-sure law of large numbers, via Kingman's subadditive ergodic theorem, for the maximal
prefix sum of an i.i.d. environment on `ℤ`.

## i. Overview

For i.i.d. integrable weights `ω : ℤ → ℝ` with law `ρ`, `animalValue ω n` is the largest prefix sum
`∑ i < a, ω i` over `a ≤ n`. It is a subadditive cocycle for the shift, so Kingman's theorem gives
almost-sure convergence of `animalValue ω n / n` to an integrable, shift-invariant limit
`animalLimit ρ`, whose integral is identified with the Fekete constant. All results are
unconditional given integrability of `ρ`.

## ii. Key results

- `shiftEnv_measurePreserving`: the shift preserves the product measure.
- `animalValue_lln_ae`: almost-sure convergence of `animalValue ω n / n`.
- `integral_animalLimit_eq_gamma`: the integral of the limit is the subadditive constant.

## iii. Table of contents

- A. The shift on environments
- B. Prefix-maximum animals
- C. Kingman limit

## iv. References

* J. F. C. Kingman, *The ergodic theory of subadditive stochastic processes*, J. Roy. Statist. Soc.
  B 30 (1968).
-/

@[expose] public section

open MeasureTheory Filter Topology Finset
open StatMech.Kingman StatMech.KingmanAE StatMech.KingmanFilling

namespace StatMech

namespace BeffaraDC

/-! ## A. The shift on environments -/

/-- The left shift of an environment on `ℤ`: `(shiftEnv ω) z = ω (z + 1)`. -/
def shiftEnv (ω : ℤ → ℝ) : ℤ → ℝ := fun z => ω (z + 1)

lemma shiftEnv_iterate (ω : ℤ → ℝ) (m : ℕ) (i : ℤ) : (shiftEnv^[m] ω) i = ω (i + m) := by
  induction m generalizing i with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', shiftEnv, ih]; push_cast; ring_nf

lemma shiftEnv_eq_piCongrLeft :
    shiftEnv = ⇑(Equiv.piCongrLeft (fun _ : ℤ => ℝ) (Equiv.addRight (-1 : ℤ))) := by
  funext ω b
  rw [show b = (Equiv.addRight (-1 : ℤ)) ((Equiv.addRight (-1 : ℤ)).symm b) from
        ((Equiv.addRight (-1 : ℤ)).apply_symm_apply b).symm,
      Equiv.piCongrLeft_apply_apply]
  simp only [shiftEnv, Equiv.coe_addRight]; ring_nf

lemma shiftEnv_measurePreserving (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    MeasurePreserving shiftEnv (Measure.infinitePi (fun _ : ℤ => ρ))
      (Measure.infinitePi (fun _ : ℤ => ρ)) := by
  have hmeas : Measurable shiftEnv := by
    rw [shiftEnv_eq_piCongrLeft]
    exact (MeasurableEquiv.piCongrLeft (fun _ : ℤ => ℝ) (Equiv.addRight (-1 : ℤ))).measurable
  refine ⟨hmeas, ?_⟩
  rw [shiftEnv_eq_piCongrLeft]
  have h := Measure.infinitePi_map_piCongrLeft (μ := fun _ : ℤ => ρ) (Equiv.addRight (-1 : ℤ))
  convert h using 2
  exact (MeasurableEquiv.coe_piCongrLeft _).symm

/-! ## B. Prefix-maximum animals -/

/-- The maximal prefix sum `∑ i < a, ω i` over `a ≤ n`, the empty prefix `a = 0` included (so the
  value is at least `0`): the weight of the best one-dimensional animal of length at most `n`
  started at `0`, the empty one included. -/
noncomputable def animalValue (ω : ℤ → ℝ) (n : ℕ) : ℝ :=
  (range (n + 1)).sup' (by simp) (fun a => ∑ i ∈ range a, ω (i : ℤ))

lemma animalValue_le_iff {ω : ℤ → ℝ} {n : ℕ} {c : ℝ} :
    animalValue ω n ≤ c ↔ ∀ a ≤ n, (∑ i ∈ range a, ω (i : ℤ)) ≤ c := by
  unfold animalValue
  rw [Finset.sup'_le_iff]
  exact ⟨fun h a ha => h a (Finset.mem_range.mpr (by omega)),
    fun h a ha => h a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))⟩

lemma animalValue_nonneg (ω : ℤ → ℝ) (n : ℕ) : 0 ≤ animalValue ω n := by
  have : (∑ i ∈ range 0, ω (i : ℤ)) ≤ animalValue ω n :=
    Finset.le_sup' (fun a => ∑ i ∈ range a, ω (i : ℤ)) (Finset.mem_range.mpr (by omega))
  simpa using this

lemma animalValue_subadditive (ω : ℤ → ℝ) (m n : ℕ) :
    animalValue ω (m + n) ≤ animalValue ω m + animalValue (shiftEnv^[m] ω) n := by
  rw [animalValue_le_iff]
  intro a ha
  by_cases hcase : a ≤ m
  · calc ∑ i ∈ range a, ω (i : ℤ) ≤ animalValue ω m :=
          Finset.le_sup' (fun a => ∑ i ∈ range a, ω (i : ℤ)) (Finset.mem_range.mpr (by omega))
      _ ≤ animalValue ω m + animalValue (shiftEnv^[m] ω) n := by
          have := animalValue_nonneg (shiftEnv^[m] ω) n; linarith
  · simp only [not_le] at hcase
    obtain ⟨k, rfl⟩ : ∃ k, a = m + k := ⟨a - m, by omega⟩
    have hk : k ≤ n := by omega
    have hsplit : ∑ i ∈ range (m + k), ω (i : ℤ)
        = (∑ i ∈ range m, ω (i : ℤ)) + ∑ j ∈ range k, ω ((m : ℤ) + j) := by
      rw [Finset.sum_range_add (fun x => ω (x : ℤ)) m k]; simp only [Nat.cast_add]
    rw [hsplit]
    have h1 : (∑ i ∈ range m, ω (i : ℤ)) ≤ animalValue ω m :=
      Finset.le_sup' (fun a => ∑ i ∈ range a, ω (i : ℤ)) (Finset.mem_range.mpr (by omega))
    have h2 : (∑ j ∈ range k, ω ((m : ℤ) + j)) ≤ animalValue (shiftEnv^[m] ω) n := by
      have heq : (∑ j ∈ range k, ω ((m : ℤ) + j)) = ∑ j ∈ range k, (shiftEnv^[m] ω) (j : ℤ) := by
        apply Finset.sum_congr rfl; intro j _; rw [shiftEnv_iterate]; ring_nf
      rw [heq]
      exact Finset.le_sup' (fun a => ∑ i ∈ range a, (shiftEnv^[m] ω) (i : ℤ))
        (Finset.mem_range.mpr (by omega))
    linarith

lemma animalValue_le_posSum (ω : ℤ → ℝ) (n : ℕ) :
    animalValue ω n ≤ ∑ i ∈ range n, (ω (i : ℤ))⁺ := by
  rw [animalValue_le_iff]
  intro a ha
  calc ∑ i ∈ range a, ω (i : ℤ) ≤ ∑ i ∈ range a, (ω (i : ℤ))⁺ := by
        apply Finset.sum_le_sum; intro i _; exact le_max_left _ _
    _ ≤ ∑ i ∈ range n, (ω (i : ℤ))⁺ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ha)
        intro i _ _; positivity

lemma measurable_animalValue (n : ℕ) : Measurable (fun ω : ℤ → ℝ => animalValue ω n) := by
  have hrw : (fun ω : ℤ → ℝ => animalValue ω n)
      = (range (n + 1)).sup' (by simp) (fun a => fun ω : ℤ → ℝ => ∑ i ∈ range a, ω (i : ℤ)) := by
    funext ω; rw [animalValue, Finset.sup'_apply]
  rw [hrw]
  exact measurable_sup' (by simp)
    (fun a _ => Finset.measurable_sum _ (fun i _ => measurable_pi_apply _))

variable {ρ : Measure ℝ}

lemma integrable_coord [IsProbabilityMeasure ρ] (hρ : Integrable (id : ℝ → ℝ) ρ) (i : ℤ) :
    Integrable (fun ω : ℤ → ℝ => ω i) (Measure.infinitePi (fun _ : ℤ => ρ)) := by
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℤ => ρ) i
  have := (hmp.integrable_comp (g := (id : ℝ → ℝ)) hρ.aestronglyMeasurable).mpr hρ
  simpa using this

lemma integrable_animalValue [IsProbabilityMeasure ρ] (hρ : Integrable (id : ℝ → ℝ) ρ) (n : ℕ) :
    Integrable (fun ω : ℤ → ℝ => animalValue ω n) (Measure.infinitePi (fun _ : ℤ => ρ)) := by
  set μ := Measure.infinitePi (fun _ : ℤ => ρ) with hμ
  have hdom : Integrable (fun ω : ℤ → ℝ => ∑ i ∈ range n, (ω (i : ℤ))⁺) μ := by
    refine integrable_finsetSum _ (fun i _ => ?_)
    exact (integrable_coord hρ (i : ℤ)).pos_part
  refine Integrable.mono' hdom (measurable_animalValue n).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (animalValue_nonneg ω n)]
  exact animalValue_le_posSum ω n

/-! ## C. Kingman limit -/

lemma animalCocycle [IsProbabilityMeasure ρ] (hρ : Integrable (id : ℝ → ℝ) ρ) :
    SubadditiveCocycle shiftEnv (Measure.infinitePi (fun _ : ℤ => ρ))
      (fun n ω => animalValue ω n) where
  measurePreserving := shiftEnv_measurePreserving ρ
  integrable := integrable_animalValue hρ
  subadditive := fun m n => Filter.Eventually.of_forall (fun ω => animalValue_subadditive ω m n)

lemma animalValue_nonneg_ae (n : ℕ) :
    0 ≤ᵐ[Measure.infinitePi (fun _ : ℤ => ρ)] (fun ω => animalValue ω n) :=
  Filter.Eventually.of_forall (fun ω => animalValue_nonneg ω n)

/-- Almost-sure law of large numbers: for a probability measure `ρ` on `ℝ` with finite mean and
  independent weights `ω i`, `i ∈ ℤ`, of law `ρ`, `animalValue ω n / n` converges almost surely, to
  the Kingman limit of the subadditive sequence `animalValue · n`. -/
lemma animalValue_lln_ae [IsProbabilityMeasure ρ] (hρ : Integrable (id : ℝ → ℝ) ρ) :
    ∀ᵐ ω ∂(Measure.infinitePi (fun _ : ℤ => ρ)),
      Tendsto (fun n => animalValue ω n / n) atTop
        (𝓝 (kingmanLimit shiftEnv (fun n ω => animalValue ω n) ω)) :=
  tendsto_div_kingmanLimit_ae_of_nonneg (animalCocycle hρ) (fun n => animalValue_nonneg_ae n)

/-- The upper limit `limsup_n animalValue ω n / n`, taken in `EReal` and cast to `ℝ` (so it is `0`
  where the `limsup` is infinite); the measure `ρ` is not used. When the weights are independent
  with law `ρ`, a probability measure with finite mean, it is the almost-sure limit of
  `animalValue ω n / n`, by Kingman's subadditive ergodic theorem. -/
@[nolint unusedArguments]
noncomputable def animalLimit (_ρ : Measure ℝ) : (ℤ → ℝ) → ℝ :=
  kingmanLimit shiftEnv (fun n ω => animalValue ω n)

lemma animalLimit_integrable [IsProbabilityMeasure ρ] (hρ : Integrable (id : ℝ → ℝ) ρ) :
    Integrable (animalLimit ρ) (Measure.infinitePi (fun _ : ℤ => ρ)) :=
  integrable_kingmanLimit (animalCocycle hρ) (fun n => animalValue_nonneg_ae n)

lemma animalLimit_nonneg_ae :
    0 ≤ᵐ[Measure.infinitePi (fun _ : ℤ => ρ)] animalLimit ρ :=
  kingmanLimit_nonneg_ae (T := shiftEnv) (fun n => animalValue_nonneg_ae n)

lemma animalLimit_shift_invariant_ae [IsProbabilityMeasure ρ] (hρ : Integrable (id : ℝ → ℝ) ρ) :
    ∀ᵐ ω ∂(Measure.infinitePi (fun _ : ℤ => ρ)),
      animalLimit ρ (shiftEnv ω) = animalLimit ρ ω := by
  have hcoc := animalCocycle hρ
  have hnn : ∀ n, 0 ≤ᵐ[Measure.infinitePi (fun _ : ℤ => ρ)] (fun ω => animalValue ω n) :=
    fun n => animalValue_nonneg_ae n
  exact kingmanLimit_comp_ae hcoc (gStar_le_gStarLow_ae hcoc hnn)
    (by filter_upwards [gStar_nonneg_ae (T := shiftEnv) hnn] with ω hω using
      lt_of_lt_of_le EReal.bot_lt_zero hω)
    (animalLimit_integrable hρ)

lemma integral_animalLimit_le [IsProbabilityMeasure ρ] (hρ : Integrable (id : ℝ → ℝ) ρ) :
    (∫ ω, animalLimit ρ ω ∂(Measure.infinitePi (fun _ : ℤ => ρ)))
      ≤ SubadditiveCocycle.gamma (animalCocycle hρ) :=
  integral_kingmanLimit_le_gamma (animalCocycle hρ) (fun n => animalValue_nonneg_ae n)

/-- For a probability measure `ρ` on `ℝ` with finite mean, the integral of the almost-sure limit
  `animalLimit ρ` of `animalValue ω n / n` under the law of independent weights of law `ρ` equals
  the subadditive constant of the animal cocycle. -/
lemma integral_animalLimit_eq_gamma [IsProbabilityMeasure ρ] (hρ : Integrable (id : ℝ → ℝ) ρ) :
    (∫ ω, animalLimit ρ ω ∂(Measure.infinitePi (fun _ : ℤ => ρ)))
      = SubadditiveCocycle.gamma (animalCocycle hρ) := by
  have hcoc := animalCocycle hρ
  have hnn : ∀ n, 0 ≤ᵐ[Measure.infinitePi (fun _ : ℤ => ρ)] (fun ω => animalValue ω n) :=
    fun n => animalValue_nonneg_ae n
  refine le_antisymm (integral_animalLimit_le hρ) ?_
  have hgamma_le : hcoc.gamma ≤ ∫ ω, gLow shiftEnv (fun n ω => animalValue ω n) ω
      ∂(Measure.infinitePi (fun _ : ℤ => ρ)) :=
    gamma_le_integral_gLow hcoc hnn
  have heq : (∫ ω, gLow shiftEnv (fun n ω => animalValue ω n) ω
        ∂(Measure.infinitePi (fun _ : ℤ => ρ)))
      = ∫ ω, animalLimit ρ ω ∂(Measure.infinitePi (fun _ : ℤ => ρ)) := by
    refine integral_congr_ae ?_
    filter_upwards [gStar_le_gStarLow_ae hcoc hnn] with ω h1
    have hle : gStarLow shiftEnv (fun n ω => animalValue ω n) ω
        = gStar shiftEnv (fun n ω => animalValue ω n) ω :=
      le_antisymm (gStarLow_le_gStar (T := shiftEnv) ω) h1
    simp only [animalLimit, kingmanLimit, gLow, hle]
  linarith [hgamma_le, heq.le, heq.ge]

lemma animalValue_eq_directed_window (ω : ℤ → ℝ) (n : ℕ) :
    animalValue ω n
      = (range (n + 1)).sup' (by simp) (fun a => ∑ i ∈ range a, ω (i : ℤ)) := rfl

end BeffaraDC

end StatMech
