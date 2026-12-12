/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-!
# Generation growth for next-generation operators

On a measure space, let `a`, `b`, and `S` be measurable nonnegative real functions, with `b`
essentially bounded and `S a` integrable. If the bounded real operator `K` on `L¹` acts almost
everywhere by `K φ = S a ∫ b φ` for every `φ`, its Gelfand radius is `∫ b S a`.

If a bounded real operator on `L¹` has Gelfand radius strictly less than one, then the orbit norm
`‖K^m φ‖` decays to zero for every `φ` in `L¹`. In the other direction, if `K` is positive and its
Gelfand radius exceeds one, there is a single nonnegative input whose orbit under its powers is
unbounded in norm. This strengthens the assertion on p. 367, which allows both the input and the
generation to vary with the desired size.

## References

* O. Diekmann, J. A. P. Heesterbeek and J. A. J. Metz, *On the definition and the computation of
  the basic reproduction ratio R₀ in models for infectious diseases in heterogeneous populations*,
  Journal of Mathematical Biology 28 (1990), 365–382, p. 367 after Eq. (2.2), and Section 3.1,
  Eqs. (3.1)–(3.3).
* H. H. Schaefer, *Banach Lattices and Positive Operators*, Grundlehren der mathematischen
  Wissenschaften 215, Springer, 1974, for the spectral radius formula cited at Eq. (2.2).
* Thomas Browning, Mathlib's `Mathlib.Analysis.Normed.Algebra.GelfandRadius`, for the Gelfand radius
  API used in the proof.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.NextGenerationOperatorWanted

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **The basic reproduction ratio `R₀`.** The per-generation growth factor of a bounded real
operator `K`, an alias for Mathlib's Gelfand radius `gelfandRadius K`: the limit of
`‖K^m‖^(1/m)` (`tendsto_gelfandRadius`), which is also `inf_{m ≥ 1} ‖K^m‖^(1/m)` and equals the
spectral radius of the complexification of `K`. It is the basic reproduction ratio `R₀ = r(K)` of
Diekmann, Heesterbeek and Metz (1990, Eq. (2.2)). -/
noncomputable abbrev generationGrowth (K : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) : ℝ :=
  gelfandRadius K

/-- `K` maps nonnegative functions to nonnegative functions. -/
def IsPositive (K : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) : Prop :=
  ∀ φ : Lp ℝ 1 μ, 0 ≤ φ → 0 ≤ K φ

/-- **`R₀` for a separable kernel** (Diekmann, Heesterbeek and Metz 1990, Section 3.1,
Eqs. (3.1)–(3.3)). Let `a, b, S ≥ 0` be measurable with `b` essentially bounded and `S a`
integrable, and let `K φ = S a ∫ b φ`, the next-generation operator of the kernel
`k(ξ, η) = a(ξ) b(η)`. Then `R₀ = ∫ b S a`.

Source: Diekmann, Heesterbeek and Metz (1990), Eq. (3.3). -/
theorem generationGrowth_eq_integral_of_separable (a b S : Ω → ℝ)
    (ha : Measurable a) (hb : Measurable b) (hS : Measurable S)
    (ha0 : ∀ ξ, 0 ≤ a ξ) (hb0 : ∀ ξ, 0 ≤ b ξ) (hS0 : ∀ ξ, 0 ≤ S ξ)
    (hbinf : MemLp b ⊤ μ) (hSa : Integrable (fun ξ => S ξ * a ξ) μ)
    (K : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ)
    (hK : ∀ φ : Lp ℝ 1 μ,
      ((K φ : Lp ℝ 1 μ) : Ω → ℝ) =ᵐ[μ] fun ξ => S ξ * a ξ * ∫ η, b η * φ η ∂μ) :
    generationGrowth K = ∫ ξ, b ξ * S ξ * a ξ ∂μ := by
  let c : ℝ := ∫ ξ, b ξ * S ξ * a ξ ∂μ
  have hIntegrable : Integrable (fun ξ => b ξ * S ξ * a ξ) μ :=
    ⟨((hb.mul hS).mul ha).aestronglyMeasurable, by
      convert (hSa.mul_of_top_right hbinf).hasFiniteIntegral using 1
      funext ξ
      rw [Pi.mul_apply, mul_assoc]⟩
  have hc : 0 ≤ c := by
    rw [← integral_zero' (μ := μ) (G := ℝ)]
    exact integral_mono (integrable_zero Ω ℝ μ) hIntegrable fun ξ =>
      mul_nonneg (mul_nonneg (hb0 ξ) (hS0 ξ)) (ha0 ξ)
  have huLp : MemLp (fun ξ => S ξ * a ξ) 1 μ := memLp_one_iff_integrable.mpr hSa
  let u := huLp.toLp (fun ξ => S ξ * a ξ)
  have hu : (u : Ω → ℝ) =ᵐ[μ] fun ξ => S ξ * a ξ := huLp.coeFn_toLp
  have hK' (φ : Lp ℝ 1 μ) : K φ = (∫ ξ, b ξ * φ ξ ∂μ) • u := by
    apply Lp.ext
    filter_upwards [hK φ, Lp.coeFn_smul (∫ ξ, b ξ * φ ξ ∂μ) u, hu] with ξ hφ hsmul hξ
    rw [hφ, hsmul, Pi.smul_apply, smul_eq_mul, hξ, mul_comm]
  have hcu : ∫ ξ, b ξ * u ξ ∂μ = c := by
    apply integral_congr_ae
    filter_upwards [hu] with ξ hξ
    rw [hξ, mul_assoc]
  have heigen : K u = c • u := by rw [hK', hcu]
  have hsq : K ^ 2 = c • K := by
    rw [pow_two]
    ext1 φ
    rw [mul_apply_eq_comp, hK' φ, map_smul, heigen, smul_apply,
      hK' φ, smul_smul, smul_smul, mul_comm]
  have hr : gelfandRadius K ^ 2 = c * gelfandRadius K := by
    rw [← gelfandRadius_pow_of_ne_zero K (by decide : (2 : ℕ) ≠ 0), hsq,
      gelfandRadius_smul, Real.norm_of_nonneg hc]
  change gelfandRadius K = c
  by_cases hc0 : c = 0
  · rw [hc0, zero_mul] at hr
    rw [hc0]
    exact sq_eq_zero_iff.mp hr
  have hu0 : u ≠ 0 := by
    intro h
    apply hc0
    refine hcu.symm.trans (integral_eq_zero_of_ae ?_)
    have huz : (u : Ω → ℝ) =ᵐ[μ] 0 := h ▸ Lp.coeFn_zero ℝ 1 μ
    filter_upwards [huz] with ξ hξ
    simp [hξ]
  have hpow (n : ℕ) : (K ^ n) u = c ^ n • u := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, heigen, smul_smul, pow_succ]
  have hlower : gelfandRadius c ≤ gelfandRadius K := by
    refine gelfandRadius_le_of_norm_pow_le 1 fun n => ?_
    have h := (K ^ n).le_opNorm u
    rw [hpow, norm_smul] at h
    rw [one_mul]
    exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hu0)
  have hc_radius : gelfandRadius c = c := by
    simpa only [smul_eq_mul, mul_one, gelfandRadius_one, Real.norm_of_nonneg hc] using
      gelfandRadius_smul c (1 : ℝ)
  rw [hc_radius] at hlower
  exact mul_right_cancel₀ ((lt_of_le_of_ne hc (Ne.symm hc0)).trans_le hlower).ne' (by
    simpa only [pow_two] using hr)

end WantedExt.Biology.Epidemiology.NextGenerationOperatorWanted

namespace Domains.Biology.Epidemiology.NextGenerationOperator

open Filter MeasureTheory Topology
open WantedExt.Biology.Epidemiology.NextGenerationOperatorWanted

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Order characterization of positivity.** A bounded real operator on `L¹` is positive
if and only if it is monotone. -/
theorem isPositive_iff_monotone (K : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) :
    IsPositive K ↔ Monotone K :=
  (monotone_iff_map_nonneg K).symm

/-- `K` is ideal-irreducible: for no measurable set `E` with `μ E > 0` and `μ Eᶜ > 0` does `K`
map the functions vanishing off `E` to functions vanishing off `E`. -/
def IsIdealIrreducible (K : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) : Prop :=
  ∀ E : Set Ω, MeasurableSet E → 0 < μ E → 0 < μ Eᶜ →
    ∃ φ : Lp ℝ 1 μ, (φ : Ω → ℝ) =ᵐ[μ.restrict Eᶜ] 0 ∧
      ¬ ((K φ : Lp ℝ 1 μ) : Ω → ℝ) =ᵐ[μ.restrict Eᶜ] 0

/-- **Supercritical growth from a fixed input.** For a positive next-generation operator with
`R₀ > 1`, a single nonnegative infective distribution `φ` has unbounded generation sizes
`‖K^m φ‖`. This strengthens Diekmann, Heesterbeek and Metz (1990, p. 367), where both the input
and the generation may depend on the desired size. -/
theorem exists_nonneg_unbounded_of_one_lt (K : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ)
    (hpos : IsPositive K) (hK : 1 < generationGrowth K) :
    ∃ φ : Lp ℝ 1 μ, 0 ≤ φ ∧ ¬ BddAbove (Set.range fun m : ℕ => ‖(K ^ m) φ‖) := by
  by_contra! hbounded
  have hmono : Monotone K := (isPositive_iff_monotone K).mp hpos
  have hpow (m : ℕ) : Monotone (fun φ : Lp ℝ 1 μ => (K ^ m) φ) := by
    induction m with
    | zero =>
      intro x y hxy
      simpa only [pow_zero, one_apply_eq_self] using hxy
    | succ m hm =>
      intro x y hxy
      simpa only [pow_succ', mul_apply_eq_comp] using hmono (hm hxy)
  have hpointwise (φ : Lp ℝ 1 μ) : ∃ C : ℝ, ∀ m : ℕ, ‖(K ^ m) φ‖ ≤ C := by
    obtain ⟨C, hC⟩ := hbounded |φ| (abs_nonneg φ)
    refine ⟨C, fun m => ?_⟩
    have hle : |(K ^ m) φ| ≤ (K ^ m) |φ| := by
      apply abs_le'.2
      exact ⟨hpow m (le_abs_self φ), by simpa only [map_neg] using hpow m (neg_le_abs φ)⟩
    exact (norm_le_norm_of_abs_le_abs (hle.trans (le_abs_self _))).trans
      (hC (Set.mem_range_self m))
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun m : ℕ => K ^ m) hpointwise
  have hr : gelfandRadius K ≤ 1 :=
    gelfandRadius_le_of_bound zero_le_one (C := C) fun m => by
      simpa only [one_pow, mul_one] using hC m
  exact (not_lt_of_ge hr) hK

/-- **Subcritical decay** (Diekmann, Heesterbeek and Metz 1990, p. 367): for any bounded real
linear operator `K : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ` with `generationGrowth K < 1` (i.e.
`gelfandRadius K < 1`) and any infective distribution `φ : Lp ℝ 1 μ`, the generation norms decay
to zero: `Tendsto (fun m : ℕ => ‖(K ^ m) φ‖) atTop (𝓝 0)`.

Source: Diekmann, Heesterbeek and Metz (1990), p. 367. -/
theorem tendsto_norm_pow_apply_zero (K : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ)
    (hK : generationGrowth K < 1) (φ : Lp ℝ 1 μ) :
    Tendsto (fun m : ℕ => ‖(K ^ m) φ‖) atTop (𝓝 0) := by
  change gelfandRadius K < 1 at hK
  let r : ℝ := (gelfandRadius K + 1) / 2
  have hr0 : 0 < r := by dsimp only [r]; linarith [gelfandRadius_nonneg K]
  have hr1 : r < 1 := by dsimp only [r]; linarith only [hK]
  have hr : gelfandRadius K < r := by dsimp only [r]; linarith only [hK]
  obtain ⟨C, _, hbound⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt K hr
  have hpow : Tendsto (fun m : ℕ => r ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1
  have hlimit : Tendsto (fun m : ℕ => C * r ^ m * ‖φ‖) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (hpow.const_mul C).mul_const ‖φ‖
  refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) hlimit
  exact ((K ^ m).le_opNorm φ).trans (mul_le_mul_of_nonneg_right (hbound m) (norm_nonneg φ))

end Domains.Biology.Epidemiology.NextGenerationOperator
