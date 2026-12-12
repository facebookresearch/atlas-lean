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
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import MathlibExt.MeasureTheory.VectorMeasure.RegularVariation

/-!
# Vectors of signed measures: linear images, integrals and the supremum over events

A finite family `μ : ι → SignedMeasure S` of signed measures on a measurable space `S` is read as a
vector of signed measures, with the vector `μ(B) = (μ^{(i)}(B))_i` of values at a set `B`. For a
linear map `L` from `EuclideanSpace ℝ ι` to `EuclideanSpace ℝ κ`, the real functions on any type
`κ`, `SignedMeasure.mapVector L μ` is the family, indexed by `κ`, of signed measures whose values at
every set are `L` applied to those of `μ`, and for a measurable `g` with values in `[0, 1]`, the
vector of its integrals of `g` is `L` applied to that of `μ`.

For such a `g`, the integral of `g` against a signed measure `ν` is at most `sup_B |ν(B)|` in
absolute value, the supremum over the measurable sets. That supremum for `ν = σ - τ` is bounded by
Mathlib's total variation distance `VectorMeasure.etvDist σ τ`, the total variation of `σ - τ`, and
is half of it when `σ` and `τ` have the same total mass.

## Main definitions

* `SignedMeasure.mapVector L μ`: the image of a vector `μ` of signed measures under a linear
  map `L`.

## Main results

* `SignedMeasure.mapVector_apply`: the values of `mapVector L μ` at a set are `L` applied to those
  of `μ`.
* `SignedMeasure.integral_mapVector`: for a measurable `g` with values in `[0, 1]`, the integrals of
  `g` against `mapVector L μ` are `L` applied to those against `μ`.
* `SignedMeasure.eNorm_integral_le_iSup`: for such a `g`, `|∫ g dν| ≤ sup_B |ν(B)|`.
* `SignedMeasure.iSup_eNorm_sub_le_etvDist`: `sup_B |σ(B) - τ(B)| ≤ etvDist σ τ`.
* `SignedMeasure.two_mul_iSup_eNorm_sub_eq_etvDist`: `2 sup_B |σ(B) - τ(B)| = etvDist σ τ` when
  `σ` and `τ` have the same total mass.
* `SignedMeasure.iSup_eNorm_sum_sub_le_etvDist`: for a linear combination `σ = ∑ i, c i • μ i` of
  signed measures and a finite measure `P`, `sup_B |σ(B) - P(B)| ≤ etvDist σ P`, and twice the
  supremum is `etvDist σ P` when `P` is a probability measure and `∑ i, c i μ^{(i)}(S) = 1`.
* `SignedMeasure.eNorm_inner_sub_integral_le`: for such `σ` and `P` and a measurable `g` with
  values in `[0, 1]`, `|⟪θ, c⟫ - ∫ g dP| ≤ sup_B |σ(B) - P(B)|`, where `θ = (∫ g dμ^{(i)})_i`, so
  that `⟪θ, c⟫ = ∫ g dσ`.
-/

@[expose] public section

set_option autoImplicit false

open Set
open scoped InnerProductSpace ENNReal

namespace MeasureTheory.SignedMeasure

variable {S ι κ : Type*} [MeasurableSpace S]

/-! ### Integrals of functions with values in `[0, 1]` -/

-- A measurable function with values in `[0, 1]` is integrable against every signed measure.
private theorem integrable_of_mem_Icc (ν : SignedMeasure S) {g : S → ℝ} (hg : Measurable g)
    (hg01 : ∀ x, g x ∈ Icc (0 : ℝ) 1) : ν.Integrable g := by
  have := SignedMeasure.isFiniteMeasure_variation ν
  exact Integrable.of_mem_Icc 0 1 hg.aemeasurable (Filter.Eventually.of_forall hg01)

-- The integral of a measurable `g` with values in `[0, 1]` against `∑ i, c i • μ i` is
-- `∑ i, c i * ∫ g dμ i`.
private theorem integral_sum_smul [Fintype ι] (μ : ι → SignedMeasure S) (c : ι → ℝ) {g : S → ℝ}
    (hg : Measurable g) (hg01 : ∀ x, g x ∈ Icc (0 : ℝ) 1) :
    ∫ᵛ x, g x ∂<•(∑ i, c i • μ i) = ∑ i, c i * ∫ᵛ x, g x ∂<•μ i := by
  rw [VectorMeasure.integral_finsetSum_vectorMeasure fun i _ =>
    integrable_of_mem_Icc (c i • μ i) hg hg01]
  simp [VectorMeasure.integral_smul_vectorMeasure]

-- For a measurable `g` with values in `[0, 1]`, the integral against a signed measure is the
-- difference of the integrals against the two parts of its Jordan decomposition.
private theorem integral_eq_posPart_sub_negPart (ν : SignedMeasure S) {g : S → ℝ}
    (hg : Measurable g) (hg01 : ∀ x, g x ∈ Icc (0 : ℝ) 1) :
    ∫ᵛ x, g x ∂<•ν = ∫ x, g x ∂ν.toJordanDecomposition.posPart -
      ∫ x, g x ∂ν.toJordanDecomposition.negPart := by
  conv_lhs => rw [← ν.toSignedMeasure_toJordanDecomposition]
  rw [JordanDecomposition.toSignedMeasure, VectorMeasure.integral_sub_vectorMeasure,
    VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure]
  · simpa [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using
      Integrable.of_mem_Icc 0 1 hg.aemeasurable (Filter.Eventually.of_forall hg01)
        (μ := ν.toJordanDecomposition.posPart)
  · simpa [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using
      Integrable.of_mem_Icc 0 1 hg.aemeasurable (Filter.Eventually.of_forall hg01)
        (μ := ν.toJordanDecomposition.negPart)

/-- **The supremum over events bounds integrals of functions between 0 and 1.** Let $\nu$ be a
signed measure on a measurable space $S$ and $g : S \to [0, 1]$ a measurable function. Then

$$
\Big\lvert \int_S g \, d\nu \Big\rvert \le \sup_B \lvert \nu(B) \rvert ,
$$

the supremum over the measurable sets $B \subseteq S$, both sides in $[0, \infty]$, where the
integral is Mathlib's integral against a vector measure.

Source: derived here from a Hahn decomposition $(P, P^c)$ of $\nu$, which gives
$\nu(P^c) \le \int_S g \, d\nu \le \nu(P)$. -/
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
            integral_mono (Integrable.of_mem_Icc 0 1 hg.aemeasurable
              (Filter.Eventually.of_forall hg01)) (integrable_const 1)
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

/-- **The supremum over events is at most the total variation distance.** Let $\sigma$ and $\tau$
be signed measures on a measurable space $S$. Then

$$
\sup_B \lvert \sigma(B) - \tau(B) \rvert \le \lvert \sigma - \tau \rvert(S),
$$

the supremum over the measurable sets $B \subseteq S$, where $\lvert \sigma - \tau \rvert$ is the
total variation of $\sigma - \tau$, so that the right side is Mathlib's total variation distance
`VectorMeasure.etvDist` of $\sigma$ and $\tau$; both sides are in $[0, \infty]$.

Source: derived here from $\lvert (\sigma - \tau)(B) \rvert \le \lvert \sigma - \tau \rvert(B)$
for every measurable set $B$. -/
theorem iSup_eNorm_sub_le_etvDist (σ τ : SignedMeasure S) :
    ⨆ (B : Set S) (_ : MeasurableSet B), ‖σ B - τ B‖ₑ ≤ VectorMeasure.etvDist σ τ :=
  iSup₂_le fun B _ => by
    rw [VectorMeasure.etvDist, ← sub_apply]
    exact (VectorMeasure.eNorm_measure_le_variation _ B).trans (measure_mono (subset_univ B))

/-- **The total variation distance is twice the supremum over events.** Let $\sigma$ and $\tau$ be
signed measures on a measurable space $S$ with the same total mass, $\sigma(S) = \tau(S)$. Then

$$
2 \sup_B \lvert \sigma(B) - \tau(B) \rvert = \lvert \sigma - \tau \rvert(S),
$$

the supremum over the measurable sets $B \subseteq S$, where $\lvert \sigma - \tau \rvert(S)$, the
total variation of $\sigma - \tau$, is Mathlib's total variation distance `VectorMeasure.etvDist`
of $\sigma$ and $\tau$; both sides are in $[0, \infty]$.

Source: derived here from a Hahn decomposition $(P, P^c)$ of $\sigma - \tau$: the total variation is
$(\sigma - \tau)(P) - (\sigma - \tau)(P^c)$, which is $2 (\sigma - \tau)(P)$ as the total masses
agree, and the supremum is $(\sigma - \tau)(P)$. -/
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

end MeasureTheory.SignedMeasure

-- The inner product of `ℝ^ι` as a sum of coordinate products.
theorem EuclideanSpace.real_inner_eq_sum_mul {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    ⟪x, y⟫_ℝ = ∑ i, x i * y i := by
  simp [PiLp.inner_apply, mul_comm]

namespace MeasureTheory.SignedMeasure

variable {S ι κ : Type*} [MeasurableSpace S]

/-- **Total variation distance from a combination of signed measures to a finite measure.** Let $S$
be a measurable space, $\iota$ a finite type, $\mu = (\mu^{(i)})_{i \in \iota}$ signed measures on
$S$, $c \in \mathbb{R}^\iota$, and $P$ a finite measure on $S$, and let
$\sigma = \sum_i c_i \, \mu^{(i)}$. Then

$$
\sup_B \Big\lvert \sum_i c_i \, \mu^{(i)}(B) - P(B) \Big\rvert \le \lvert \sigma - P \rvert(S),
$$

the supremum over the measurable sets $B \subseteq S$, where $\lvert \sigma - P \rvert(S)$ is
Mathlib's total variation distance `VectorMeasure.etvDist` of $\sigma$ and $P$, read as a signed
measure; and if $P$ is a probability measure and $\sum_i c_i \, \mu^{(i)}(S) = 1$, then twice the
supremum is $\lvert \sigma - P \rvert(S)$. Both sides are in $[0, \infty]$.

Source: derived here from `iSup_eNorm_sub_le_etvDist` and `two_mul_iSup_eNorm_sub_eq_etvDist`. -/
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

/-- **Integral of a function against a combination of signed measures and against a measure.** Let
$S$ be a measurable space, $\iota$ a finite type, $\mu = (\mu^{(i)})_{i \in \iota}$ signed measures
on $S$, $c \in \mathbb{R}^\iota$, $P$ a finite measure on $S$ and $V : S \to [0, 1]$ a measurable
function, and let $\theta = (\int_S V \, d\mu^{(i)})_{i \in \iota}$, so that
$\langle \theta, c \rangle$ is the integral of $V$ against $\sum_i c_i \, \mu^{(i)}$. Then

$$
\Big\lvert \langle \theta, c \rangle - \int_S V \, dP \Big\rvert
  \le \sup_B \Big\lvert \sum_i c_i \, \mu^{(i)}(B) - P(B) \Big\rvert ,
$$

the supremum over the measurable sets $B \subseteq S$, both sides in $[0, \infty]$.

Source: A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, *FLAMBE: Structural Complexity and
Representation Learning of Low Rank MDPs*, arXiv:2006.10814v2, Appendix A.1, the step of the proof
of Lemma 1 that bounds, for $V$ with values in $[0, 1]$, the difference of the expectations of $V$
under a model's transition and under the true one by their total variation distance, which the
source does not normalize; derived here from `eNorm_integral_le_iSup`. -/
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
      VectorMeasure.integral_toSignedMeasure, EuclideanSpace.real_inner_eq_sum_mul]
    simp [mul_comm]
  rw [heq]
  exact (eNorm_integral_le_iSup ν hV hV01).trans (iSup₂_mono fun B hB => by rw [hνB B hB])

/-! ### Linear images of vectors of signed measures -/

-- The coordinates of `L v` for a linear map `L` from `EuclideanSpace ℝ ι` to `EuclideanSpace ℝ κ`:
-- `(L v)_k = ∑ j, (L e_j)_k v_j`.
private theorem apply_eq_sum_single [Fintype ι] [DecidableEq ι]
    (L : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ) (v : EuclideanSpace ℝ ι) (k : κ) :
    L v k = ∑ j, L (EuclideanSpace.single j 1) k * v j := by
  conv_lhs => rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr v]
  simp [map_sum, map_smul, mul_comm]

/-- **Image of a vector of signed measures under a linear map.** Let $S$ be a measurable space,
$\iota$ a finite type and $\kappa$ a type, let $\mu = (\mu^{(j)})_{j \in \iota}$ be signed measures
on $S$, and let $L : \mathbb{R}^\iota \to \mathbb{R}^\kappa$ be a linear map from the Euclidean
space $\mathbb{R}^\iota$ to the real functions on $\kappa$ (`EuclideanSpace ℝ ι` and
`EuclideanSpace ℝ κ`). The image of $\mu$ under $L$ is the family
$L\mu = ((L\mu)^{(k)})_{k \in \kappa}$ of the signed measures

$$
(L\mu)^{(k)} = \sum_{j \in \iota} (L e_j)_k \, \mu^{(j)},
$$

where the $e_j$ are the standard basis vectors of $\mathbb{R}^\iota$.

Source: standard; it is the action of the matrix of $L$ on a vector of signed measures. -/
noncomputable def mapVector [Fintype ι] [DecidableEq ι]
    (L : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ) (μ : ι → SignedMeasure S) :
    κ → SignedMeasure S :=
  fun k => ∑ j, L (EuclideanSpace.single j 1) k • μ j

/-- **Values of the image of a vector of signed measures.** Let $\mu = (\mu^{(j)})_{j \in \iota}$ be
signed measures on a measurable space $S$, for a finite type $\iota$, and let
$L : \mathbb{R}^\iota \to \mathbb{R}^\kappa$ be a linear map to the real functions on a type
$\kappa$ (`EuclideanSpace ℝ ι` and `EuclideanSpace ℝ κ`). For every set $B \subseteq S$ and every
$k \in \kappa$, the signed measure $(L\mu)^{(k)}$ of `mapVector` gives $B$ the value
$\big(L(\mu(B))\big)_k$, where $\mu(B) = (\mu^{(j)}(B))_{j \in \iota}$: the vector of
values of $L\mu$ at $B$ is $L$ applied to that of $\mu$.

Source: derived here from the definition and the linearity of $L$. -/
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

/-- **Integrals against the image of a vector of signed measures.** Let
$\mu = (\mu^{(j)})_{j \in \iota}$ be signed measures on a measurable space $S$, for a finite type
$\iota$, let $L : \mathbb{R}^\iota \to \mathbb{R}^\kappa$ be a linear map to the real functions on a
type $\kappa$ (`EuclideanSpace ℝ ι` and `EuclideanSpace ℝ κ`), and let $g : S \to [0, 1]$ be
measurable. Then the vector of the integrals of $g$ against the signed measures $(L\mu)^{(k)}$ of
`mapVector` is $L$ applied to the vector of the integrals of $g$ against the $\mu^{(j)}$:

$$
\Big( \int_S g \, d(L\mu)^{(k)} \Big)_{k \in \kappa}
  = L\Big( \Big( \int_S g \, d\mu^{(j)} \Big)_{j \in \iota} \Big),
$$

the integrals being Mathlib's integrals against vector measures.

Source: derived here from the linearity of the integral in the measure. -/
theorem integral_mapVector [Fintype ι] [DecidableEq ι]
    (L : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ) (μ : ι → SignedMeasure S) {g : S → ℝ}
    (hg : Measurable g) (hg01 : ∀ x, g x ∈ Icc (0 : ℝ) 1) :
    (WithLp.toLp 2 fun k => ∫ᵛ x, g x ∂<•mapVector L μ k : EuclideanSpace ℝ κ) =
      L (WithLp.toLp 2 fun j => ∫ᵛ x, g x ∂<•μ j) := by
  ext k
  rw [apply_eq_sum_single]
  simp only [mapVector, integral_sum_smul μ _ hg hg01]

end MeasureTheory.SignedMeasure
