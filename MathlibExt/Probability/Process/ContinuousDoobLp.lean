/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.Probability.DoobLpInequality
import Mathlib.Data.Finset.Sort

/-!
# Doob's maximal inequality in continuous time

For a nonnegative submartingale with continuous paths and any real exponent `p > 1`,
`Submartingale.lintegral_iSup_rpow_le` bounds the moment of its running maximum by
`(p / (p - 1)) ^ p` times the terminal moment.
-/

open MeasureTheory Set
open scoped NNReal ENNReal

namespace MathlibExt.Probability.ContinuousDoobWanted.Submartingale

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}

/-- Reindex the observation grid and apply the discrete maximal inequality. -/
private lemma finite_grid_moment [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Submartingale X ℱ μ) (h0 : ∀ s ω, 0 ≤ X s ω) {t : ℝ≥0}
    (s : Finset ℝ≥0) (ht : t ∈ s) (hs : ∀ u ∈ s, u ≤ t) {p : ℝ} (hp : 1 < p) :
    ∫⁻ ω, ENNReal.ofReal (s.sup' ⟨t, ht⟩ X ω) ^ p ∂μ ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ ω, ENNReal.ofReal (X t ω) ^ p ∂μ := by
  classical
  let e := s.orderEmbOfFin rfl
  let τ : ℕ → ℝ≥0 := fun k ↦ if hk : k < s.card then e ⟨k, hk⟩ else t
  have hτ : Monotone τ := by
    intro i j hij
    dsimp [τ]
    split_ifs with hi hj hj
    · exact e.monotone hij
    · exact hs _ (s.orderEmbOfFin_mem rfl _)
    · omega
    · rfl
  let Fs : Filtration ℕ m :=
    ⟨fun k ↦ ℱ (τ k), fun _ _ h ↦ ℱ.mono (hτ h), fun k ↦ ℱ.le (τ k)⟩
  have hdisc : Submartingale (fun k ↦ X (τ k)) Fs μ :=
    ⟨fun k ↦ hX.stronglyMeasurable _, fun _ _ hij ↦ hX.ae_le_condExp (hτ hij),
      fun k ↦ hX.integrable _⟩
  have hmax (ω : Ω) : (Finset.range (s.card + 1)).sup' Finset.nonempty_range_add_one
      (fun k ↦ X (τ k) ω) = s.sup' ⟨t, ht⟩ X ω := by
    rw [Finset.sup'_apply (⟨t, ht⟩ : s.Nonempty) X ω]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun k _ ↦ Finset.le_sup' (fun u ↦ X u ω) ?_
      dsimp [τ]
      split_ifs
      · exact s.orderEmbOfFin_mem rfl _
      · exact ht
    · refine Finset.sup'_le _ _ fun u hu ↦ ?_
      let k := (s.orderIsoOfFin rfl).symm ⟨u, hu⟩
      have hku : τ k = u := by
        simp [τ, k.isLt, e, ← Finset.coe_orderIsoOfFin_apply, k]
      rw [← hku]
      exact Finset.le_sup' (fun j ↦ X (τ j) ω)
        (Finset.mem_range.mpr (Nat.lt_succ_of_lt k.isLt))
  have h := hdisc.doob_lp_maximal_ineq hp s.card
  simpa only [posPart_of_nonneg (h0 _ _), hmax, τ, lt_irrefl, dite_false] using h

end MathlibExt.Probability.ContinuousDoobWanted.Submartingale

namespace MathlibExt.Probability.ContinuousDoobWanted

/-- **Doob's `L^p` maximal inequality in continuous time.** Let `X` be a nonnegative
submartingale indexed by `ℝ≥0` with continuous paths, and `p > 1`. For every `t ≥ 0`,
`E[(sup_{0 ≤ s ≤ t} X s)^p] ≤ (p / (p - 1))^p E[X_t^p]` (Le Gall, *Brownian Motion, Martingales,
and Stochastic Calculus*, Chapter 3, section "Continuous time martingales and supermartingales";
the discrete-time inequality is Proposition 12.4.3 of his ENS notes). The integrals are lower
Lebesgue integrals, so the statement needs no integrability assumption on `X_t^p`. -/
public theorem Submartingale.lintegral_iSup_rpow_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {X : ℝ≥0 → Ω → ℝ} (hX : Submartingale X ℱ μ) (hnonneg : ∀ t ω, 0 ≤ X t ω)
    (hcont : ∀ ω, Continuous fun t ↦ X t ω) {p : ℝ} (hp : 1 < p) (t : ℝ≥0) :
    ∫⁻ ω, (⨆ s : Set.Icc (0 : ℝ≥0) t, ENNReal.ofReal (X s ω)) ^ p ∂μ ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ ω, ENNReal.ofReal (X t ω) ^ p ∂μ := by
  classical
  have hp0 : 0 < p := by linarith
  have hm (u : ℝ≥0) := ((hX.stronglyMeasurable u).mono (ℱ.le u)).measurable
  let I := Set.Icc (0 : ℝ≥0) t
  have : Nonempty I := ⟨⟨t, zero_le, le_rfl⟩⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq I
  -- Include the terminal time on every grid.
  let grid (n : ℕ) := insert t ((Finset.range n).image fun k ↦ (d k : ℝ≥0))
  have ht (n : ℕ) : t ∈ grid n := Finset.mem_insert_self _ _
  have hne (n : ℕ) : (grid n).Nonempty := ⟨t, ht n⟩
  let M (n : ℕ) := (grid n).sup' (hne n) X
  have hmM (n : ℕ) : Measurable (M n) := Finset.measurable_sup' (hne n) (fun u _ ↦ hm u)
  have hmono : Monotone M := by
    intro i j hij
    exact Finset.sup'_mono X (Finset.insert_subset_insert _
      (Finset.image_subset_image (Finset.range_mono hij))) (hne i)
  have hbound (n : ℕ) : ∫⁻ ω, ENNReal.ofReal (M n ω) ^ p ∂μ ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ ω, ENNReal.ofReal (X t ω) ^ p ∂μ := by
    apply Submartingale.finite_grid_moment hX hnonneg (grid n) (ht n) _ hp
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · rfl
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu
      exact (d k).property.2
  -- Every dense sample appears on some finite grid.
  have hsup (ω : Ω) : (⨆ s : I, ENNReal.ofReal (X s ω)) ≤
      ⨆ n, ENNReal.ofReal (M n ω) := by
    refine iSup_le fun s ↦ hd.induction_on s
      (isClosed_le (ENNReal.continuous_ofReal.comp ((hcont ω).comp continuous_subtype_val))
        continuous_const) ?_
    intro k
    have hk : (d k : ℝ≥0) ∈ grid (k + 1) := Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨k, Finset.mem_range_succ_iff.mpr le_rfl, rfl⟩)
    exact le_iSup_of_le (k + 1) (ENNReal.ofReal_le_ofReal (Finset.le_sup' X hk ω))
  calc
    _ ≤ ∫⁻ ω, (⨆ n, ENNReal.ofReal (M n ω)) ^ p ∂μ :=
      lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow (hsup ω) hp0.le
    _ = ⨆ n, ∫⁻ ω, ENNReal.ofReal (M n ω) ^ p ∂μ := by
      simp_rw [ENNReal.iSup_rpow_of_pos hp0]
      exact lintegral_iSup (fun n ↦ (hmM n).ennreal_ofReal.pow_const p)
        (fun i j hij ω ↦ ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hmono hij ω)) hp0.le)
    _ ≤ _ := iSup_le hbound

end MathlibExt.Probability.ContinuousDoobWanted
