/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.TotalVariation
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import MathlibExt.MeasureTheory.VectorMeasure.RegularVariation

/-!
# Vectors of signed measures: linear images, integrals and the supremum over events

For a finite family `μ : ι → SignedMeasure S` of signed measures, read as a vector of signed
measures, and a linear map `L` of Euclidean spaces, `SignedMeasure.mapVector L μ` is the vector of
signed measures whose values at a set are `L` applied to those of `μ` (`mapVector_apply`), and the
vector of its integrals of a function is `L` applied to that of `μ` (`integral_mapVector`).

For a measurable `g` with values in `[0, 1]`, the integral of `g` against a signed measure `ν` is at
most `sup_B |ν(B)|` in absolute value, the supremum over the measurable sets
(`eNorm_integral_le_iSup`). That supremum for `ν = σ - τ` is bounded by Mathlib's total variation
distance `VectorMeasure.etvDist σ τ`, the total variation of `σ - τ`, and is half of it when `σ` and
`τ` have the same total mass (`iSup_eNorm_sub_le_etvDist`, `two_mul_iSup_eNorm_sub_eq_etvDist`).
`iSup_eNorm_sum_sub_le_etvDist` and `eNorm_inner_sub_integral_le` state these facts for a linear
combination `∑ i, c i • μ i` against a finite measure.
-/

@[expose] public section

set_option autoImplicit false

open Set
open scoped InnerProductSpace ENNReal

namespace MeasureTheory.SignedMeasure

variable {S ι κ : Type*} [MeasurableSpace S]

/-! ### Integrals of functions with values in `[0, 1]` -/

-- A measurable function with values in `[0, 1]` is integrable against every signed measure.
theorem integrable_of_mem_Icc (ν : SignedMeasure S) {g : S → ℝ} (hg : Measurable g)
    (hg01 : ∀ x, g x ∈ Icc (0 : ℝ) 1) : ν.Integrable g := by
  have := SignedMeasure.isFiniteMeasure_variation ν
  refine Integrable.of_bound hg.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hg01 x).1]
  exact (hg01 x).2

-- The integral of a measurable `g` with values in `[0, 1]` against `∑ i, c i • μ i` is
-- `∑ i, c i * ∫ g dμ i`.
theorem integral_sum_smul [Fintype ι] (μ : ι → SignedMeasure S) (c : ι → ℝ) {g : S → ℝ}
    (hg : Measurable g) (hg01 : ∀ x, g x ∈ Icc (0 : ℝ) 1) :
    ∫ᵛ x, g x ∂<•(∑ i, c i • μ i) = ∑ i, c i * ∫ᵛ x, g x ∂<•μ i := by
  rw [VectorMeasure.integral_finsetSum_vectorMeasure fun i _ =>
    integrable_of_mem_Icc (c i • μ i) hg hg01]
  simp [VectorMeasure.integral_smul_vectorMeasure]

-- A measurable `g` with values in `[0, 1]` is integrable against every finite measure.
private theorem integrable_of_mem_Icc' (m : Measure S) [IsFiniteMeasure m] {g : S → ℝ}
    (hg : Measurable g) (hg01 : ∀ x, g x ∈ Icc (0 : ℝ) 1) : Integrable g m := by
  refine Integrable.of_bound hg.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hg01 x).1]
  exact (hg01 x).2

-- For a measurable `g` with values in `[0, 1]`, the integral against a signed measure is the
-- difference of the integrals against the two parts of its Jordan decomposition.
theorem integral_eq_posPart_sub_negPart (ν : SignedMeasure S) {g : S → ℝ}
    (hg : Measurable g) (hg01 : ∀ x, g x ∈ Icc (0 : ℝ) 1) :
    ∫ᵛ x, g x ∂<•ν = ∫ x, g x ∂ν.toJordanDecomposition.posPart -
      ∫ x, g x ∂ν.toJordanDecomposition.negPart := by
  conv_lhs => rw [← ν.toSignedMeasure_toJordanDecomposition]
  rw [JordanDecomposition.toSignedMeasure, VectorMeasure.integral_sub_vectorMeasure,
    VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure]
  · simpa [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using
      integrable_of_mem_Icc' ν.toJordanDecomposition.posPart hg hg01
  · simpa [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using
      integrable_of_mem_Icc' ν.toJordanDecomposition.negPart hg hg01

-- For a measurable `g` with values in `[0, 1]`, `|∫ g dν| ≤ sup_B |ν(B)|`, the supremum over the
-- measurable sets: by a Hahn decomposition `(i, iᶜ)`, `ν(iᶜ) ≤ ∫ g dν ≤ ν(i)`.
theorem eNorm_integral_le_iSup (ν : SignedMeasure S) {g : S → ℝ} (hg : Measurable g)
    (hg01 : ∀ x, g x ∈ Icc (0 : ℝ) 1) :
    ‖∫ᵛ x, g x ∂<•ν‖ₑ ≤ ⨆ (B : Set S) (_ : MeasurableSet B), ‖ν B‖ₑ := by
  obtain ⟨i, hi₁, hi₂, hi₃, hpos, hneg⟩ := ν.toJordanDecomposition_spec
  have hp : ν.toJordanDecomposition.posPart.real univ = ν i := by
    rw [hpos, SignedMeasure.toMeasureOfZeroLE_real_apply _ hi₂ hi₁ MeasurableSet.univ, inter_univ]
  have hn : ν.toJordanDecomposition.negPart.real univ = -ν iᶜ := by
    rw [hneg, SignedMeasure.toMeasureOfLEZero_real_apply _ hi₃ hi₁.compl MeasurableSet.univ,
      inter_univ]
  have hbound : ∀ m : Measure S, IsFiniteMeasure m →
      0 ≤ ∫ x, g x ∂m ∧ ∫ x, g x ∂m ≤ m.real univ := fun m _ =>
    ⟨integral_nonneg fun x => (hg01 x).1, by
      calc ∫ x, g x ∂m ≤ ∫ _x, (1 : ℝ) ∂m :=
            integral_mono (integrable_of_mem_Icc' m hg hg01) (integrable_const 1)
              fun x => (hg01 x).2
        _ = m.real univ := by simp⟩
  obtain ⟨hp0, hp1⟩ := hbound ν.toJordanDecomposition.posPart inferInstance
  obtain ⟨hn0, hn1⟩ := hbound ν.toJordanDecomposition.negPart inferInstance
  rw [integral_eq_posPart_sub_negPart ν hg hg01, Real.eNorm_eq_ofReal_abs]
  have habs : |∫ x, g x ∂ν.toJordanDecomposition.posPart -
      ∫ x, g x ∂ν.toJordanDecomposition.negPart| ≤ max |ν i| |ν iᶜ| := by
    rw [abs_le]
    constructor
    · have := neg_abs_le (ν iᶜ)
      have := le_max_right |ν i| |ν iᶜ|
      linarith
    · have := le_abs_self (ν i)
      have := le_max_left |ν i| |ν iᶜ|
      linarith
  calc ENNReal.ofReal |∫ x, g x ∂ν.toJordanDecomposition.posPart -
        ∫ x, g x ∂ν.toJordanDecomposition.negPart|
      ≤ ENNReal.ofReal (max |ν i| |ν iᶜ|) := ENNReal.ofReal_le_ofReal habs
    _ = max ‖ν i‖ₑ ‖ν iᶜ‖ₑ := by
      rw [ENNReal.ofReal_max, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
    _ ≤ ⨆ (B : Set S) (_ : MeasurableSet B), ‖ν B‖ₑ :=
      max_le (le_iSup₂_of_le i hi₁ le_rfl) (le_iSup₂_of_le iᶜ hi₁.compl le_rfl)

/-! ### The supremum over events and the total variation distance -/

-- `sup_B |σ(B) - τ(B)| ≤ etvDist σ τ`, Mathlib's total variation distance.
theorem iSup_eNorm_sub_le_etvDist (σ τ : SignedMeasure S) :
    ⨆ (B : Set S) (_ : MeasurableSet B), ‖σ B - τ B‖ₑ ≤ VectorMeasure.etvDist σ τ :=
  iSup₂_le fun B _ => by
    rw [VectorMeasure.etvDist, ← sub_apply]
    exact (VectorMeasure.eNorm_measure_le_variation _ B).trans (measure_mono (subset_univ B))

-- When the total masses agree, `2 sup_B |σ(B) - τ(B)| = etvDist σ τ`: a Hahn decomposition
-- `(i, iᶜ)` of `σ - τ` gives `etvDist σ τ = (σ - τ)(i) - (σ - τ)(iᶜ) = 2 (σ - τ)(i)`.
theorem two_mul_iSup_eNorm_sub_eq_etvDist (σ τ : SignedMeasure S) (h : σ univ = τ univ) :
    2 * ⨆ (B : Set S) (_ : MeasurableSet B), ‖σ B - τ B‖ₑ = VectorMeasure.etvDist σ τ := by
  set ν := σ - τ with hν
  have hνB : ∀ B, σ B - τ B = ν B := fun B => (sub_apply σ τ B).symm
  simp_rw [hνB]
  obtain ⟨i, hi₁, hi₂, hi₃, hpos, hneg⟩ := ν.toJordanDecomposition_spec
  set p := ν.toJordanDecomposition.posPart
  set n := ν.toJordanDecomposition.negPart
  have hp : p.real univ = ν i := by
    rw [hpos, SignedMeasure.toMeasureOfZeroLE_real_apply _ hi₂ hi₁ MeasurableSet.univ, inter_univ]
  have hn : n.real univ = -ν iᶜ := by
    rw [hneg, SignedMeasure.toMeasureOfLEZero_real_apply _ hi₃ hi₁.compl MeasurableSet.univ,
      inter_univ]
  have hsum : ν i + ν iᶜ = 0 := by
    have := ν.of_union disjoint_compl_right hi₁ hi₁.compl
    rw [union_compl_self] at this
    rw [← this, hν, sub_apply, h, sub_self]
  have hi0 : 0 ≤ ν i := hp ▸ measureReal_nonneg
  have hle : ∀ B, MeasurableSet B → |ν B| ≤ ν i := fun B hB => by
    rw [ν.apply_eq_posPart_real_sub_negPart_real hB, abs_le]
    have h1 : p.real B ≤ p.real univ := measureReal_mono (subset_univ B)
    have h2 : n.real B ≤ n.real univ := measureReal_mono (subset_univ B)
    have h3 : 0 ≤ p.real B := measureReal_nonneg
    have h4 : 0 ≤ n.real B := measureReal_nonneg
    constructor <;> linarith
  have hsup : ⨆ (B : Set S) (_ : MeasurableSet B), ‖ν B‖ₑ = ENNReal.ofReal (ν i) :=
    le_antisymm (iSup₂_le fun B hB => by
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (hle B hB))
      (le_iSup₂_of_le i hi₁ (by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hi0]))
  have hvar : VectorMeasure.etvDist σ τ = p univ + n univ := by
    rw [VectorMeasure.etvDist, ← hν, ← SignedMeasure.totalVariation_eq_variation,
      SignedMeasure.totalVariation, add_apply]
  rw [hsup, hvar, ← ofReal_measureReal (measure_ne_top p univ),
    ← ofReal_measureReal (measure_ne_top n univ), hp, hn, show -ν iᶜ = ν i by linarith, two_mul]

/-! ### Linear combinations against a finite measure -/

-- The inner product of `ℝ^ι` as a sum of coordinate products.
private theorem inner_eq_sum_mul [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    ⟪x, y⟫_ℝ = ∑ i, x i * y i := by
  simp [PiLp.inner_apply, mul_comm]

-- For a finite measure `P`, Mathlib's total variation distance `etvDist` between
-- `∑ i, c i • μ i` and `P` bounds `sup_B |∑ i, c i μ^{(i)}(B) - P(B)|`, and is twice it when `P`
-- is a probability measure and `∑ i, c i • μ i` has total mass one.
theorem iSup_eNorm_sum_sub_le_etvDist [Fintype ι] (P : Measure S) [IsFiniteMeasure P]
    (c : EuclideanSpace ℝ ι) (μ : ι → SignedMeasure S) :
    (⨆ (B : Set S) (_ : MeasurableSet B), ‖∑ i, c i * μ i B - P.real B‖ₑ) ≤
        VectorMeasure.etvDist (∑ i, c i • μ i) P.toSignedMeasure ∧
      (IsProbabilityMeasure P → ∑ i, c i * μ i univ = 1 →
        2 * (⨆ (B : Set S) (_ : MeasurableSet B), ‖∑ i, c i * μ i B - P.real B‖ₑ) =
          VectorMeasure.etvDist (∑ i, c i • μ i) P.toSignedMeasure) := by
  have hB : ∀ B, MeasurableSet B →
      ‖∑ i, c i * μ i B - P.real B‖ₑ = ‖(∑ i, c i • μ i) B - P.toSignedMeasure B‖ₑ :=
    fun B hB => by simp [Measure.toSignedMeasure_apply_measurable hB]
  have hsup : (⨆ (B : Set S) (_ : MeasurableSet B), ‖∑ i, c i * μ i B - P.real B‖ₑ) =
      ⨆ (B : Set S) (_ : MeasurableSet B), ‖(∑ i, c i • μ i) B - P.toSignedMeasure B‖ₑ :=
    iSup_congr fun B => iSup_congr fun hB' => hB B hB'
  refine ⟨hsup ▸ iSup_eNorm_sub_le_etvDist _ _, fun hP hc => ?_⟩
  rw [hsup, two_mul_iSup_eNorm_sub_eq_etvDist]
  simp [Measure.toSignedMeasure_apply_measurable MeasurableSet.univ, hc]

-- For a finite measure `P` and a measurable `V` with values in `[0, 1]`, with
-- `θ = (∫ V dμ^{(i)})_i`, the integral `⟪θ, c⟫` of `V` against `∑ i, c i • μ i` differs from
-- `∫ V dP` by at most `sup_B |∑ i, c i μ^{(i)}(B) - P(B)|`.
theorem eNorm_inner_sub_integral_le [Fintype ι] (P : Measure S) [IsFiniteMeasure P]
    (c : EuclideanSpace ℝ ι) (μ : ι → SignedMeasure S) {V : S → ℝ} (hV : Measurable V)
    (hV01 : ∀ x, V x ∈ Icc (0 : ℝ) 1) :
    ‖⟪(WithLp.toLp 2 fun i => ∫ᵛ x, V x ∂<•μ i : EuclideanSpace ℝ ι), c⟫_ℝ - ∫ x, V x ∂P‖ₑ ≤
      ⨆ (B : Set S) (_ : MeasurableSet B), ‖∑ i, c i * μ i B - P.real B‖ₑ := by
  set ν : SignedMeasure S := ∑ i, c i • μ i - P.toSignedMeasure with hν
  have hνB : ∀ B, MeasurableSet B → ν B = ∑ i, c i * μ i B - P.real B := fun B hB => by
    simp [ν, Measure.toSignedMeasure_apply_measurable hB]
  have heq : ⟪(WithLp.toLp 2 fun i => ∫ᵛ x, V x ∂<•μ i : EuclideanSpace ℝ ι), c⟫_ℝ -
      ∫ x, V x ∂P = ∫ᵛ x, V x ∂<•ν := by
    rw [hν, VectorMeasure.integral_sub_vectorMeasure (integrable_of_mem_Icc _ hV hV01)
      (integrable_of_mem_Icc _ hV hV01), integral_sum_smul μ c hV hV01,
      VectorMeasure.integral_toSignedMeasure, inner_eq_sum_mul]
    simp [mul_comm]
  rw [heq]
  exact (eNorm_integral_le_iSup ν hV hV01).trans (iSup₂_mono fun B hB => by rw [hνB B hB])

/-! ### Linear images of vectors of signed measures -/

-- The coordinates of `L v` for a linear map `L` of Euclidean spaces:
-- `(L v)_k = ∑ j, (L e_j)_k v_j`.
private theorem apply_eq_sum_single [Fintype ι] [DecidableEq ι]
    (L : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ) (v : EuclideanSpace ℝ ι) (k : κ) :
    L v k = ∑ j, L (EuclideanSpace.single j 1) k * v j := by
  conv_lhs => rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr v]
  simp [map_sum, map_smul, mul_comm]

-- The image `L μ` of a vector `μ` of signed measures under a linear map `L` of Euclidean spaces:
-- `(L μ)^{(k)} = ∑ j, (L e_j)_k μ^{(j)}`, so that `(L μ)(B) = L(μ(B))` (`mapVector_apply`).
noncomputable def mapVector [Fintype ι] [DecidableEq ι]
    (L : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ) (μ : ι → SignedMeasure S) :
    κ → SignedMeasure S :=
  fun k => ∑ j, L (EuclideanSpace.single j 1) k • μ j

-- The vector of values of `L μ` at a set is `L` applied to that of `μ`.
theorem mapVector_apply [Fintype ι] [DecidableEq ι]
    (L : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ) (μ : ι → SignedMeasure S) (k : κ)
    (B : Set S) : mapVector L μ k B = L (WithLp.toLp 2 fun j => μ j B) k := by
  rw [apply_eq_sum_single]
  simp [mapVector]

-- The map `-1` negates a vector of signed measures.
theorem mapVector_neg_id [Fintype ι] [DecidableEq ι] (μ : ι → SignedMeasure S) :
    mapVector (-LinearMap.id) μ = -μ := by
  funext k
  ext B hB
  rw [mapVector_apply]
  simp

-- For a measurable `g` with values in `[0, 1]`, the vector of integrals of `g` against `L μ` is
-- `L` applied to the vector of integrals against `μ`.
theorem integral_mapVector [Fintype ι] [DecidableEq ι]
    (L : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ) (μ : ι → SignedMeasure S) {g : S → ℝ}
    (hg : Measurable g) (hg01 : ∀ x, g x ∈ Icc (0 : ℝ) 1) :
    (WithLp.toLp 2 fun k => ∫ᵛ x, g x ∂<•mapVector L μ k : EuclideanSpace ℝ κ) =
      L (WithLp.toLp 2 fun j => ∫ᵛ x, g x ∂<•μ j) := by
  ext k
  rw [apply_eq_sum_single]
  simp only [mapVector, integral_sum_smul μ _ hg hg01]

end MeasureTheory.SignedMeasure
