/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.TriangularValueLaw
public import MathlibExt.GameTheory.MechanismDesign.VirtualRevenueSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite-parameter triangular value laws and their single-agent virtual-revenue bound

Jin, Lu, Tang and Xiao ("Tight revenue gaps among simple mechanisms", *SIAM J. Comput.* 49(5)
(2020), 927–958; arXiv:1804.00480v2, §2.1 (triangular laws and `TRI(∞)`), §2.2 Lemma 1, proved in
Appendix B) consider finite-parameter triangular laws `TRI(v, q)` with top value `v ≥ 0` and
monopoly quantile `q ∈ [0, 1]`, whose CDF is `(1 - q) p / ((1 - q) p + v q)` for `p ∈ [0, v)`
wherever this denominator is positive, and `1` for `p ≥ v`. Here `IsFiniteTriangularLawWith μ v q`
parameterizes the positive-quantile family `q ∈ (0, 1]`: nondegenerate triangular laws `triLaw θ`
(`0 < q < 1`, `v = θ.v > 0`, `q = θ.r / (θ.v + θ.r)`) and deterministic point masses
`Measure.dirac v` (`q = 1`, `v ≥ 0`). Every source law with finite `v` is covered, though not under
every source parameter. For `q = 0` and `v > 0` the formula is `1` on `(0, v)` and `0 / 0` at
`p = 0`; right continuity of the CDF then gives the value `1` at `0`, so the law is the point mass
at `0`. Reading `0 / 0` as `0`, as totalized division does, would not give a right-continuous CDF.
For `v = 0` the formula has an empty domain and the law is again the point mass at `0`. Both cases
are represented only as `Measure.dirac 0` with parameters `(0, 1)`. Unbounded limiting laws `TRI(∞)`
are excluded from this class.

## Main declarations

* `IsFiniteTriangularLawWith μ v q`: inductive parameterization of `triLaw θ` and
  `Measure.dirac v` (`v ≥ 0`), carrying the exact top value `v` and top-atom probability `q`.
* `IsFiniteTriangularLaw μ`: unparameterized predicate `∃ v q, IsFiniteTriangularLawWith μ v q`,
  with `isFiniteTriangularLaw_iff`, `measure_Iio_zero`, `isRegular`, and `isProbabilityMeasure`.
* Revenue-curve calculus for `triLaw θ`: `limitAtZero_revenueCurve_triLaw` (`= 0`, no endpoint
  mass at infinity), `rightSlope_revenueCurve_triLaw_lt` (`= θ.v` on `(0, q)`),
  `rightSlope_revenueCurve_triLaw_gt` (`= -θ.r` on `(q, 1)`), and `quantilePrice_triLaw_of_le`
  (`= θ.v` on `(0, q]`).
* Single-agent payment upper bounds: `integral_payment_le_top_triLaw_support`,
  `integral_payment_le_top_of_isFiniteTriangularLawWith_support`, and
  `integral_payment_le_top_of_isFiniteTriangularLawWith_ae` show `∫ t, P t ∂μ ≤ v * q * Q v` for a
  single-agent mechanism with integrable, possibly negative payment `P`. The carrier forms ask for
  incentive compatibility only for types and reports in a carrier `S` (on `S × S`), with
  `Q ∈ [0, 1]` and individual rationality on `S`; the almost-everywhere form asks, at almost every
  type, for incentive compatibility against every report `s ≥ 0`. Here `Q v` is the allocation at
  the top value `v`, not the sale probability `∫ t, Q t ∂μ`. For one buyer, Jin, Lu, Tang and Xiao
  obtain the optimal revenue `v q`, attained by the price `v`, from the virtual values of a
  triangular law (Appendix B, proof of Lemma 1); they do not state the allocation-dependent
  payment bound `v q Q(v)` for an arbitrary mechanism. The theorems here give that bound
  under the stated hypotheses. They are not Lemma 1's multi-buyer revenue
  identity or a revenue ratio, and for the point masses (`q = 1`, including `v = 0`) the bound is
  proved directly.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw (rightSlope)

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-! ### Finite-parameter triangular laws (including `q = 1` point masses) -/

/-- A finite-parameter triangular law with top value `v ≥ 0` and top-atom probability
`q ∈ (0, 1]`: either a nondegenerate triangular law `triLaw θ` (`0 < q < 1`, `v = θ.v > 0`,
`q = θ.r / (θ.v + θ.r)`) or a deterministic point mass `Measure.dirac v` (`q = 1`, `v ≥ 0`).
A source law with `q = 0` or `v = 0` is the point mass at `0` and is represented as
`dirac le_rfl`, with parameters `(0, 1)`. Unbounded limiting laws `TRI(∞)` are excluded. -/
inductive IsFiniteTriangularLawWith : Measure ℝ → ℝ → ℝ → Prop
  | tri (θ : TriParam) : IsFiniteTriangularLawWith (triLaw θ) θ.v (θ.r / (θ.v + θ.r))
  | dirac {v : ℝ} (hv : 0 ≤ v) : IsFiniteTriangularLawWith (Measure.dirac v) v 1

/-- Unparameterized predicate for a finite-parameter triangular law (either `triLaw θ` or
`Measure.dirac v` with `v ≥ 0`). -/
def IsFiniteTriangularLaw (μ : Measure ℝ) : Prop :=
  ∃ v q, IsFiniteTriangularLawWith μ v q

/-- Characterization of `IsFiniteTriangularLaw` as the union of nondegenerate `triLaw θ` and
nonnegative point masses `Measure.dirac v`. -/
theorem isFiniteTriangularLaw_iff {μ : Measure ℝ} :
    IsFiniteTriangularLaw μ ↔
      (∃ θ : TriParam, μ = triLaw θ) ∨ (∃ v : ℝ, 0 ≤ v ∧ μ = Measure.dirac v) := by
  constructor
  · rintro ⟨v, q, h⟩
    cases h with
    | tri θ => exact Or.inl ⟨θ, rfl⟩
    | dirac hv => exact Or.inr ⟨v, hv, rfl⟩
  · rintro (⟨θ, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact ⟨θ.v, θ.r / (θ.v + θ.r), IsFiniteTriangularLawWith.tri θ⟩
    · exact ⟨v, 1, IsFiniteTriangularLawWith.dirac hv⟩

namespace IsFiniteTriangularLawWith

theorem isFiniteTriangularLaw {μ : Measure ℝ} {v q : ℝ}
    (h : IsFiniteTriangularLawWith μ v q) : IsFiniteTriangularLaw μ :=
  ⟨v, q, h⟩

theorem v_nonneg {μ : Measure ℝ} {v q : ℝ} (h : IsFiniteTriangularLawWith μ v q) : 0 ≤ v := by
  cases h with
  | tri θ => exact θ.v_pos.le
  | dirac hv => exact hv

theorem q_pos {μ : Measure ℝ} {v q : ℝ} (h : IsFiniteTriangularLawWith μ v q) : 0 < q := by
  cases h with
  | tri θ => exact div_pos θ.r_pos (add_pos θ.v_pos θ.r_pos)
  | dirac _ => exact zero_lt_one

theorem q_le_one {μ : Measure ℝ} {v q : ℝ} (h : IsFiniteTriangularLawWith μ v q) : q ≤ 1 := by
  cases h with
  | tri θ => exact (div_le_one (add_pos θ.v_pos θ.r_pos)).mpr (by linarith [θ.v_pos])
  | dirac _ => exact le_rfl

theorem isProbabilityMeasure {μ : Measure ℝ} {v q : ℝ}
    (h : IsFiniteTriangularLawWith μ v q) : IsProbabilityMeasure μ := by
  cases h with
  | tri θ => infer_instance
  | dirac _ => infer_instance

theorem measure_Iio_zero {μ : Measure ℝ} {v q : ℝ}
    (h : IsFiniteTriangularLawWith μ v q) : μ (Iio 0) = 0 := by
  cases h with
  | tri θ => exact triLaw_Iio_zero θ
  | dirac hv =>
    rw [Measure.dirac_apply' _ measurableSet_Iio]
    simp [Set.indicator, not_lt.mpr hv]

theorem measure_Ioi_top {μ : Measure ℝ} {v q : ℝ}
    (h : IsFiniteTriangularLawWith μ v q) : μ (Ioi v) = 0 := by
  cases h with
  | tri θ =>
    have h1 := triLaw_Iic θ θ.v
    simp only [triCDFFun, le_refl, ↓reduceIte, ENNReal.ofReal_one] at h1
    rw [← compl_Iic, prob_compl_eq_zero_iff measurableSet_Iic]
    exact h1
  | dirac _ =>
    rw [Measure.dirac_apply' _ measurableSet_Ioi]
    simp [Set.indicator]

theorem isRegular {μ : Measure ℝ} {v q : ℝ}
    (h : IsFiniteTriangularLawWith μ v q) : IsRegular μ := by
  cases h with
  | tri θ => exact isRegular_triLaw θ
  | dirac _ => exact isRegular_dirac _

theorem acceptProb_top {μ : Measure ℝ} {v q : ℝ}
    (h : IsFiniteTriangularLawWith μ v q) : acceptProb μ v = q := by
  cases h with
  | tri θ =>
    rw [acceptProb_triLaw, ite_eq_right (lt_irrefl _), max_eq_left θ.v_pos.le]
  | dirac _ =>
    rw [acceptProb_dirac, ite_eq_left le_rfl]

-- The measure-facing form of `acceptProb_top`, used by `real_singleton_top` and by importers.
theorem real_Ici_top {μ : Measure ℝ} {v q : ℝ}
    (h : IsFiniteTriangularLawWith μ v q) : μ.real (Ici v) = q :=
  h.acceptProb_top

theorem real_Iio_top {μ : Measure ℝ} {v q : ℝ}
    (h : IsFiniteTriangularLawWith μ v q) : μ.real (Iio v) = 1 - q := by
  have := h.isProbabilityMeasure
  rw [real_Iio_eq_one_sub_acceptProb, h.acceptProb_top]

theorem real_singleton_top {μ : Measure ℝ} {v q : ℝ}
    (h : IsFiniteTriangularLawWith μ v q) : μ.real {v} = q := by
  have := h.isProbabilityMeasure
  have hsplit : Ici v = {v} ∪ Ioi v := by
    ext x
    simp [le_iff_eq_or_lt]
  have hdisj : Disjoint ({v} : Set ℝ) (Ioi v) :=
    Set.disjoint_singleton_left.mpr (lt_irrefl v)
  have hzero : μ.real (Ioi v) = 0 := by
    rw [measureReal_def, h.measure_Ioi_top, ENNReal.toReal_zero]
  rw [← h.real_Ici_top, hsplit, measureReal_union hdisj measurableSet_Ioi, hzero, add_zero]

end IsFiniteTriangularLawWith

namespace IsFiniteTriangularLaw

theorem isProbabilityMeasure {μ : Measure ℝ} (h : IsFiniteTriangularLaw μ) :
    IsProbabilityMeasure μ := by
  rcases h with ⟨_, _, h'⟩
  exact h'.isProbabilityMeasure

theorem measure_Iio_zero {μ : Measure ℝ} (h : IsFiniteTriangularLaw μ) : μ (Iio 0) = 0 := by
  rcases h with ⟨_, _, h'⟩
  exact h'.measure_Iio_zero

theorem isRegular {μ : Measure ℝ} (h : IsFiniteTriangularLaw μ) : IsRegular μ := by
  rcases h with ⟨_, _, h'⟩
  exact h'.isRegular

end IsFiniteTriangularLaw

/-! ### Revenue-curve calculus and single-agent virtual-revenue bound on triangular laws -/

section SingleAgentTriangular

theorem quantilePrice_triLaw_of_le (θ : TriParam) {u : ℝ} (hu0 : 0 < u)
    (huq : u ≤ θ.r / (θ.v + θ.r)) : quantilePrice (triLaw θ) u = θ.v := by
  have hq1 : θ.r / (θ.v + θ.r) ≤ 1 :=
    (div_le_one (add_pos θ.v_pos θ.r_pos)).mpr (by linarith [θ.v_pos])
  rw [quantilePrice, setOf_le_acceptProb_triLaw θ hu0 (huq.trans hq1), ite_eq_left huq, csSup_Iic]

theorem revenueCurve_triLaw_of_le (θ : TriParam) {u : ℝ} (hu0 : 0 < u)
    (huq : u ≤ θ.r / (θ.v + θ.r)) : revenueCurve (triLaw θ) u = θ.v * u := by
  have hq1 : θ.r / (θ.v + θ.r) ≤ 1 :=
    (div_le_one (add_pos θ.v_pos θ.r_pos)).mpr (by linarith [θ.v_pos])
  rw [revenueCurve_triLaw θ hu0 (huq.trans hq1)]
  rw [le_div_iff₀ (add_pos θ.v_pos θ.r_pos)] at huq
  exact min_eq_left (by nlinarith)

theorem revenueCurve_triLaw_of_ge (θ : TriParam) {u : ℝ} (huq : θ.r / (θ.v + θ.r) ≤ u)
    (hu1 : u ≤ 1) : revenueCurve (triLaw θ) u = θ.r * (1 - u) := by
  have hq0 : 0 < θ.r / (θ.v + θ.r) := div_pos θ.r_pos (add_pos θ.v_pos θ.r_pos)
  rw [revenueCurve_triLaw θ (hq0.trans_le huq) hu1]
  rw [div_le_iff₀ (add_pos θ.v_pos θ.r_pos)] at huq
  exact min_eq_right (by nlinarith)

/-- A nondegenerate triangular law `triLaw θ` has zero endpoint mass at infinity:
`limitAtZero (revenueCurve (triLaw θ)) = 0`. -/
theorem limitAtZero_revenueCurve_triLaw (θ : TriParam) :
    limitAtZero (revenueCurve (triLaw θ)) = 0 := by
  have hq0 : 0 < θ.r / (θ.v + θ.r) := div_pos θ.r_pos (add_pos θ.v_pos θ.r_pos)
  have hnn : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ revenueCurve (triLaw θ) x := fun x hx =>
    revenueCurve_nonneg_of_mem_Ioc (triLaw_Iio_zero θ) hx
  have hlim1 : Tendsto (revenueCurve (triLaw θ)) (𝓝[>] 0)
      (𝓝 (limitAtZero (revenueCurve (triLaw θ)))) :=
    tendsto_limitAtZero (isRegular_triLaw θ) hnn
  have hlim2 : Tendsto (revenueCurve (triLaw θ)) (𝓝[>] 0) (𝓝 0) := by
    have hlin : Tendsto (fun u : ℝ => θ.v * u) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun u : ℝ => θ.v * u) := continuous_const.mul continuous_id
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    refine hlin.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hq0] with u hu
    exact (revenueCurve_triLaw_of_le θ hu.1 hu.2.le).symm
  exact tendsto_nhds_unique hlim1 hlim2

/-- Let `q = θ.r / (θ.v + θ.r)` be the probability mass at the top value `θ.v`. On the open
interval `(0, q)` the right slope of `triLaw θ`'s revenue curve is identically `θ.v`. -/
theorem rightSlope_revenueCurve_triLaw_lt (θ : TriParam) {u : ℝ} (hu0 : 0 < u)
    (huq : u < θ.r / (θ.v + θ.r)) : rightSlope (revenueCurve (triLaw θ)) u = θ.v := by
  unfold rightSlope
  have hderiv : HasDerivWithinAt (fun x : ℝ => θ.v * x) θ.v (Ioi u) u := by
    simpa using ((hasDerivAt_id u).const_mul θ.v).hasDerivWithinAt
  have heq : revenueCurve (triLaw θ) =ᶠ[𝓝[>] u] fun x => θ.v * x := by
    filter_upwards [Ioo_mem_nhdsGT huq] with x hx
    exact revenueCurve_triLaw_of_le θ (hu0.trans hx.1) hx.2.le
  have h := hderiv.congr_of_eventuallyEq heq (revenueCurve_triLaw_of_le θ hu0 huq.le)
  exact h.derivWithin (uniqueDiffWithinAt_Ioi u)

/-- Let `q = θ.r / (θ.v + θ.r)` be the probability mass at the top value `θ.v`. On the open
interval `(q, 1)` the right slope of `triLaw θ`'s revenue curve is identically `-θ.r`. -/
theorem rightSlope_revenueCurve_triLaw_gt (θ : TriParam) {u : ℝ}
    (huq : θ.r / (θ.v + θ.r) < u) (hu1 : u < 1) :
    rightSlope (revenueCurve (triLaw θ)) u = -θ.r := by
  unfold rightSlope
  have hderiv : HasDerivWithinAt (fun x : ℝ => θ.r * (1 - x)) (-θ.r) (Ioi u) u := by
    have h := ((hasDerivAt_id u).const_sub (1 : ℝ)).const_mul θ.r
    simpa using h.hasDerivWithinAt
  have heq : revenueCurve (triLaw θ) =ᶠ[𝓝[>] u] fun x => θ.r * (1 - x) := by
    filter_upwards [Ioo_mem_nhdsGT hu1] with x hx
    exact revenueCurve_triLaw_of_ge θ (huq.le.trans hx.1.le) hx.2.le
  have h := hderiv.congr_of_eventuallyEq heq (revenueCurve_triLaw_of_ge θ huq.le hu1.le)
  exact h.derivWithin (uniqueDiffWithinAt_Ioi u)

theorem antitone_quantileAlloc (μ : Measure ℝ) (Q : ℝ → ℝ) :
    Antitone (quantileAlloc μ Q) := by
  intro q₁ q₂ hq
  refine measureReal_mono fun u hu => lt_of_le_of_lt hq hu

theorem quantileAlloc_mem_Icc (μ : Measure ℝ) (Q : ℝ → ℝ) (q : ℝ) :
    quantileAlloc μ Q q ∈ Icc (0 : ℝ) 1 := by
  have : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- **Single-agent payment bound on a triangular law, carrier form.** For a single buyer with value
law `triLaw θ`, let `S` be a set whose complement is `triLaw θ`-null, and consider a single-agent
mechanism with allocation `Q` in `[0, 1]` on `S`, incentive compatible for types and reports in `S`,
individually rational at every type in `S`, and payment `P` integrable under `triLaw θ`. Types and
reports outside `S` are not constrained. Then the expected payment is at most `θ.v * q * Q θ.v` with
`q = θ.r / (θ.v + θ.r)`, the top-atom probability. Here `Q θ.v` is the allocation at the top
value, not the sale probability.

Source: Jin, Lu, Tang and Xiao, “Tight revenue gaps among simple mechanisms”, *SIAM J. Comput.*
49(5) (2020), 927–958; arXiv:1804.00480v2, Appendix B, proof of Lemma 1. For `v > 0` and
`0 < q < 1`, a value in `(0, v)` has virtual value `-v q / (1 - q)` and the top atom has virtual
value `v`. For one buyer the paper obtains optimal revenue `v q`, attained by posting `v`. Here
that virtual-value calculation gives the allocation-dependent payment bound `v q Q(v)`; the paper
does not state this bound for arbitrary mechanisms. -/
theorem integral_payment_le_top_triLaw_support (θ : TriParam) {S : Set ℝ}
    (hS : triLaw θ Sᶜ = 0) {Q P : ℝ → ℝ}
    (hIC : ∀ s ∈ S, ∀ t ∈ S, t * Q s - P s ≤ truthfulUtility Q P t)
    (hQ : ∀ t ∈ S, Q t ∈ Icc (0 : ℝ) 1) (hIR : ∀ t ∈ S, 0 ≤ truthfulUtility Q P t)
    (hP : Integrable P (triLaw θ)) :
    ∫ t, P t ∂(triLaw θ) ≤ θ.v * (θ.r / (θ.v + θ.r)) * Q θ.v := by
  set μ := triLaw θ with hμ
  set q := θ.r / (θ.v + θ.r) with hqdef
  have hq0 : 0 < q := div_pos θ.r_pos (add_pos θ.v_pos θ.r_pos)
  have hq1 : q < 1 := (div_lt_one (add_pos θ.v_pos θ.r_pos)).mpr (by linarith [θ.v_pos])
  have h0 : μ (Iio 0) = 0 := triLaw_Iio_zero θ
  have hreg : IsRegular μ := isRegular_triLaw θ
  have hbound := integral_payment_le_virtualRevenue_support h0 hreg hS hIC hQ hIR hP
  rw [limitAtZero_revenueCurve_triLaw θ, zero_mul, zero_add] at hbound
  have hnn : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ revenueCurve μ x := fun x hx =>
    revenueCurve_nonneg_of_mem_Ioc h0 hx
  have hr'i : IntegrableOn (rightSlope (revenueCurve μ)) (Ioc 0 1) :=
    integrableOn_rightSlope hreg hnn
  have hXmeas : Measurable (quantileAlloc μ Q) := (antitone_quantileAlloc μ Q).measurable
  have hprod_int :
      IntegrableOn (fun u => rightSlope (revenueCurve μ) u * quantileAlloc μ Q u) (Ioc 0 1) := by
    have hcomm : IntegrableOn (fun u => quantileAlloc μ Q u * rightSlope (revenueCurve μ) u)
        (Ioc 0 1) := by
      refine Integrable.bdd_mul hr'i hXmeas.aestronglyMeasurable (c := 1) (ae_of_all _ fun u => ?_)
      have hmem := quantileAlloc_mem_Icc μ Q u
      rw [Real.norm_of_nonneg hmem.1]
      exact hmem.2
    exact hcomm.congr_fun (fun u _ => mul_comm _ _) measurableSet_Ioc
  have hunion : Ioc (0 : ℝ) 1 = Ioc 0 q ∪ Ioc q 1 := (Ioc_union_Ioc_eq_Ioc hq0.le hq1.le).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) q) (Ioc q 1) := Ioc_disjoint_Ioc_of_le le_rfl
  rw [hunion, setIntegral_union hdisj measurableSet_Ioc
    (hprod_int.mono_set (Ioc_subset_Ioc_right hq1.le))
    (hprod_int.mono_set (Ioc_subset_Ioc_left hq0.le))] at hbound
  have hXae : ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) 1)),
      quantileAlloc μ Q u = Q (quantilePrice μ u) := by
    have hae : ∀ᵐ t ∂μ, t ∈ S := ae_iff.2 hS
    have hQe : ExAnteRelaxation.envelopeAlloc S Q P =ᵐ[μ] Q :=
      hae.mono fun t ht => ExAnteRelaxation.envelopeAlloc_of_mem ht
    have h1 := quantileAlloc_ae_eq h0 (P := ExAnteRelaxation.envelopePay S Q P)
      (fun b => ExAnteRelaxation.isIncentiveCompatibleOn_envelope hIC hQ hIR 0 b)
      (fun t _ => ExAnteRelaxation.envelopeAlloc_mem hIC hQ t)
    have hmap : ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) 1)),
        ExAnteRelaxation.envelopeAlloc S Q P (quantilePrice μ u) = Q (quantilePrice μ u) := by
      have hG := aemeasurable_quantilePrice h0
      rw [← map_quantilePrice_restrict_Ioc h0] at hQe
      exact ae_of_ae_map hG hQe
    filter_upwards [h1, hmap] with u hu1 hu2
    rw [quantileAlloc_congr_ae h0 hQe.symm, hu1, hu2]
  have hleft : ∫ u in Ioc (0 : ℝ) q, rightSlope (revenueCurve μ) u * quantileAlloc μ Q u =
      θ.v * q * Q θ.v := by
    have hXsub : ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) q)),
        quantileAlloc μ Q u = Q (quantilePrice μ u) :=
      ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hq1.le) hXae
    have hne : ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) q)), u ≠ q := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      have hvol : ∀ᵐ (u : ℝ) ∂volume, u ≠ q := by rw [ae_iff]; simp
      exact hvol.mono fun u hu _ => hu
    have hcongr : ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) q)),
        rightSlope (revenueCurve μ) u * quantileAlloc μ Q u = θ.v * Q θ.v := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hXsub, hne] with u hu hXu hneq
      have huq : u < q := lt_of_le_of_ne hu.2 hneq
      rw [rightSlope_revenueCurve_triLaw_lt θ hu.1 huq, hXu,
        quantilePrice_triLaw_of_le θ hu.1 hu.2]
    rw [integral_congr_ae hcongr, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioc_of_le hq0.le, sub_zero]
    ring
  have hright : ∫ u in Ioc q 1, rightSlope (revenueCurve μ) u * quantileAlloc μ Q u ≤ 0 := by
    have hne : ∀ᵐ u ∂(volume.restrict (Ioc q 1)), u ≠ 1 := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      have hvol : ∀ᵐ (u : ℝ) ∂volume, u ≠ 1 := by rw [ae_iff]; simp
      exact hvol.mono fun u hu _ => hu
    have hle : ∀ᵐ u ∂(volume.restrict (Ioc q 1)),
        rightSlope (revenueCurve μ) u * quantileAlloc μ Q u ≤ 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with u hu hne1
      have hu1 : u < 1 := lt_of_le_of_ne hu.2 hne1
      rw [rightSlope_revenueCurve_triLaw_gt θ hu.1 hu1]
      have hX0 := (quantileAlloc_mem_Icc μ Q u).1
      nlinarith [θ.r_pos]
    exact integral_nonpos_of_ae hle
  linarith

/-- **Single-agent payment bound on a finite triangular law, carrier form.** Let `μ` be `triLaw θ`
with top value `v = θ.v` and top-atom probability `q = θ.r / (θ.v + θ.r)`, or `Measure.dirac v` with
`v ≥ 0` and `q = 1` (`IsFiniteTriangularLawWith μ v q`). Let `S` be a set whose complement is
`μ`-null, and consider a single-agent mechanism with allocation `Q` in `[0, 1]` on `S`, incentive
compatible for types and reports in `S`, individually rational at every type in `S`, and payment `P`
integrable under `μ`. Types and reports outside `S` are not constrained. Then the expected payment
is at most `v * q * Q v`, where `Q v` is the allocation at the top value, not the sale probability.

Source: Jin, Lu, Tang and Xiao, “Tight revenue gaps among simple mechanisms”, *SIAM J. Comput.*
49(5) (2020), 927–958; arXiv:1804.00480v2, Appendix B, proof of Lemma 1. For `v > 0` and
`0 < q < 1`, a value in `(0, v)` has virtual value `-v q / (1 - q)` and the top atom has virtual
value `v`. For one buyer the paper obtains optimal revenue `v q`, attained by posting `v`. Here
that virtual-value calculation gives the allocation-dependent payment bound `v q Q(v)`; the paper
does not state this bound for arbitrary mechanisms. For `q = 1`, individual rationality at the
deterministic value `v` gives the bound directly, including at `v = 0`. -/
theorem integral_payment_le_top_of_isFiniteTriangularLawWith_support {μ : Measure ℝ} {v q : ℝ}
    (h : IsFiniteTriangularLawWith μ v q) {S : Set ℝ} (hS : μ Sᶜ = 0) {Q P : ℝ → ℝ}
    (hIC : ∀ s ∈ S, ∀ t ∈ S, t * Q s - P s ≤ truthfulUtility Q P t)
    (hQ : ∀ t ∈ S, Q t ∈ Icc (0 : ℝ) 1) (hIR : ∀ t ∈ S, 0 ≤ truthfulUtility Q P t)
    (hP : Integrable P μ) :
    ∫ t, P t ∂μ ≤ v * q * Q v := by
  cases h with
  | tri θ => exact integral_payment_le_top_triLaw_support θ hS hIC hQ hIR hP
  | dirac _ =>
    rw [integral_dirac]
    have hvS : v ∈ S := by
      by_contra hnot
      have hle : Measure.dirac v {v} ≤ Measure.dirac v Sᶜ :=
        measure_mono (Set.singleton_subset_iff.mpr hnot)
      rw [hS, Measure.dirac_apply' _ (measurableSet_singleton v)] at hle
      simp at hle
    have hIRv := hIR v hvS
    unfold truthfulUtility at hIRv
    linarith

/-- **Single-agent payment bound on a finite triangular law, almost-everywhere form.** Let `μ` be
`triLaw θ` with top value `v = θ.v` and top-atom probability `q = θ.r / (θ.v + θ.r)`, or
`Measure.dirac v` with `v ≥ 0` and `q = 1`. Consider a single-agent mechanism that, at `μ`-almost
every type `t`, is incentive compatible against every report `s ≥ 0`, has allocation `Q t ∈ [0, 1]`
and is individually rational, with payment `P` integrable under `μ`. Then the expected payment is at
most `v * q * Q v`, where `Q v` is the allocation at the top value, not the sale probability.

Source: Jin, Lu, Tang and Xiao, “Tight revenue gaps among simple mechanisms”, *SIAM J. Comput.*
49(5) (2020), 927–958; arXiv:1804.00480v2, Appendix B, proof of Lemma 1. For `v > 0` and
`0 < q < 1`, a value in `(0, v)` has virtual value `-v q / (1 - q)` and the top atom has virtual
value `v`. For one buyer the paper obtains optimal revenue `v q`, attained by posting `v`. Here
that virtual-value calculation gives the allocation-dependent payment bound `v q Q(v)`; the paper
does not state this bound for arbitrary mechanisms. For `q = 1`, individual rationality at the
deterministic value `v` gives the bound directly, including at `v = 0`. -/
theorem integral_payment_le_top_of_isFiniteTriangularLawWith_ae {μ : Measure ℝ} {v q : ℝ}
    (h : IsFiniteTriangularLawWith μ v q) {Q P : ℝ → ℝ}
    (hIC : ∀ᵐ t ∂μ, ∀ s, 0 ≤ s → t * Q s - P s ≤ truthfulUtility Q P t)
    (hQ : ∀ᵐ t ∂μ, Q t ∈ Icc (0 : ℝ) 1) (hIR : ∀ᵐ t ∂μ, 0 ≤ truthfulUtility Q P t)
    (hP : Integrable P μ) :
    ∫ t, P t ∂μ ≤ v * q * Q v := by
  have hpos : ∀ᵐ t ∂μ, 0 ≤ t := by
    rw [ae_iff]
    have : {a : ℝ | ¬ 0 ≤ a} = Iio 0 := by ext; simp
    rw [this]
    exact h.measure_Iio_zero
  set S : Set ℝ := {t | 0 ≤ t ∧ (∀ s, 0 ≤ s → t * Q s - P s ≤ truthfulUtility Q P t) ∧
    Q t ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ truthfulUtility Q P t} with hSdef
  have hS : μ Sᶜ = 0 := by
    have : ∀ᵐ t ∂μ, t ∈ S := by
      filter_upwards [hpos, hIC, hQ, hIR] with t h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    exact ae_iff.1 this
  exact integral_payment_le_top_of_isFiniteTriangularLawWith_support h hS
    (fun s hs t ht => ht.2.1 s hs.1) (fun t ht => ht.2.2.1) (fun t ht => ht.2.2.2) hP

end SingleAgentTriangular

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
