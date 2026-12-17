/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.HasLaw

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! # Asymmetric Laplace and double Pareto laws -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MathlibExt.Economics.AsymmetricLaplaceWanted

/-- The two-sided exponential density with location `m`, right rate `α`, and left rate `β`. -/
noncomputable def laplaceDensity (m α β x : ℝ) : ℝ :=
  α * β / (α + β) *
    if m ≤ x then Real.exp (-α * (x - m)) else Real.exp (-β * (m - x))

/-- Distinct decay rates distinguish the asymmetric case. -/
def asymmetricRates (α β : ℝ) : Prop := α ≠ β

/-- The measure obtained from the two-sided exponential density in drift and scale parameters. -/
noncomputable def alLaw (m a σ : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (laplaceDensity m
    ((Real.sqrt (a ^ 2 + 2 * σ ^ 2) - a) / σ ^ 2)
    ((Real.sqrt (a ^ 2 + 2 * σ ^ 2) + a) / σ ^ 2) x)

/-- A probability law with the specified two-rate density and its exponential pushforward. -/
def distributionData (m α β : ℝ) : Type :=
  { laws : ProbabilityMeasure ℝ × ProbabilityMeasure ℝ //
    (laws.1 : Measure ℝ) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (laplaceDensity m α β x)) ∧
    (laws.1 : Measure ℝ) = alLaw m (1 / α - 1 / β) (Real.sqrt (2 / (α * β))) ∧
    ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Y : Ω → ℝ),
      (HasLaw Y (laws.2 : Measure ℝ) P ↔
        (∀ᵐ ω ∂P, 0 < Y ω) ∧
          HasLaw (fun ω ↦ Real.log (Y ω)) (laws.1 : Measure ℝ) P) ∧
      (HasLaw Y (laws.2 : Measure ℝ) P →
        (∀ y : ℝ, Real.exp m ≤ y →
          P.real {ω | y < Y ω} = β / (α + β) * (y / Real.exp m) ^ (-α)) ∧
        (∀ y : ℝ, 0 < y → y ≤ Real.exp m →
          P.real {ω | Y ω < y} = α / (α + β) * (y / Real.exp m) ^ β)) }

/-- The successor pushforward of Mathlib's geometric law. For positive `p` it counts trials
up to and including the first success. At `p = 0` the input law is a point mass at zero by
convention, so this measure is a point mass at one, not a waiting time for success. -/
noncomputable def positiveGeometricMeasure (p : unitInterval) : Measure ℕ :=
  (geometricMeasure p).map Nat.succ

/-- The positive-integer geometric law together with its masses and first moment. -/
def geometricData (p : unitInterval) : Type :=
  { μ : ProbabilityMeasure ℕ //
    (μ : Measure ℕ) = positiveGeometricMeasure p ∧
    (μ : Measure ℕ).real {0} = 0 ∧
    (∀ n : ℕ, 1 ≤ n →
      (μ : Measure ℕ).real {n} = (1 - (p : ℝ)) ^ (n - 1) * (p : ℝ)) ∧
    Integrable (fun n : ℕ ↦ (n : ℝ)) (μ : Measure ℕ) ∧
    (∫ n : ℕ, (n : ℝ) ∂(μ : Measure ℕ)) = 1 / (p : ℝ) }

end MathlibExt.Economics.AsymmetricLaplaceWanted
end

namespace MathlibExt.Economics.AsymmetricLaplaceWanted
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal

private noncomputable abbrev L (m α β : ℝ) :=
  volume.withDensity fun x => ENNReal.ofReal (laplaceDensity m α β x)

-- On either half-line the translated exponential splits into a constant and exp(rate * x).
private lemma upper_mass {α β : ℝ} (ha : 0 < α) (hb : 0 < β) {m z : ℝ} (hz : m ≤ z) :
    L m α β (Ioi z) = ENNReal.ofReal (β / (α + β) * exp (-α * (z - m))) := by
  let c := α * β / (α + β)
  let d := c * exp (α * m)
  have formula (x : ℝ) (hx : x ∈ Ioi z) : laplaceDensity m α β x = d * exp (-α * x) := by
    rw [laplaceDensity, ite_eq_left (hz.trans (mem_Ioi.mp hx).le)]
    dsimp only [d, c]; rw [mul_assoc, ← exp_add]; congr 2; ring
  rw [withDensity_apply _ measurableSet_Ioi, setLIntegral_congr_fun measurableSet_Ioi
    (fun x hx => congrArg ENNReal.ofReal (formula x hx)), ← ofReal_integral_eq_lintegral_ofReal
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) z).const_mul d)
    (ae_of_all _ (fun x => mul_nonneg (by dsimp [d, c]; positivity) (exp_pos _).le)),
    integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr ha)]
  congr 1; dsimp only [d, c]; rw [show -α * (z - m) = α * m + -α * z by ring, exp_add]
  field_simp

private lemma lower_mass {α β : ℝ} (ha : 0 < α) (hb : 0 < β) {m z : ℝ} (hz : z ≤ m) :
    L m α β (Iic z) = ENNReal.ofReal (α / (α + β) * exp (β * (z - m))) := by
  let c := α * β / (α + β)
  let d := c * exp (-β * m)
  have formula (x : ℝ) (hx : x ∈ Iic z) : laplaceDensity m α β x = d * exp (β * x) := by
    have le := (mem_Iic.mp hx).trans hz
    dsimp only [laplaceDensity, d, c]; rw [mul_assoc, ← exp_add]
    split_ifs with h
    · rw [le_antisymm le h]; simp
    · congr 2; ring
  rw [withDensity_apply _ measurableSet_Iic, setLIntegral_congr_fun measurableSet_Iic
    (fun x hx => congrArg ENNReal.ofReal (formula x hx)), ← ofReal_integral_eq_lintegral_ofReal
    ((integrableOn_exp_mul_Iic hb z).const_mul d)
    (ae_of_all _ (fun x => mul_nonneg (by dsimp [d, c]; positivity) (exp_pos _).le)),
    integral_const_mul, integral_exp_mul_Iic hb]
  congr 1; dsimp only [d, c]; rw [show β * (z - m) = -β * m + β * z by ring, exp_add]
  field_simp

private lemma isProb {α β : ℝ} (ha : 0 < α) (hb : 0 < β) (m : ℝ) :
    IsProbabilityMeasure (L m α β) := by
  constructor
  rw [← Set.Ioi_union_Iic (a := m), measure_union (Set.disjoint_left.mpr
    (fun x hx hy => (not_lt.mpr (mem_Iic.mp hy)) (mem_Ioi.mp hx))) measurableSet_Iic,
    upper_mass ha hb le_rfl, lower_mass ha hb le_rfl]
  simp only [sub_self, mul_zero, exp_zero, mul_one]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div,
    add_comm β α, div_self (by positivity), ENNReal.ofReal_one]

private lemma parametrization {α β : ℝ} (ha : 0 < α) (hb : 0 < β) (m : ℝ) :
    L m α β = alLaw m (1 / α - 1 / β) (√(2 / (α * β))) := by
  have sum : 0 < 1 / α + 1 / β := by positivity
  have root : √((1 / α - 1 / β)^2 + 2 * (2 / (α * β))) = 1 / α + 1 / β := by
    apply (sqrt_eq_iff_mul_self_eq (by positivity) sum.le).mpr
    field_simp; ring
  unfold alLaw; rw [sq_sqrt (by positivity), root]
  have ra : (1 / α + 1 / β - (1 / α - 1 / β)) / (2 / (α * β)) = α := by field_simp; ring
  have rb : (1 / α + 1 / β + (1 / α - 1 / β)) / (2 / (α * β)) = β := by field_simp; ring
  rw [ra, rb]

private noncomputable def continuousData (m α β : ℝ) (ha : 0 < α) (hb : 0 < β) :
    distributionData m α β := by
  let μ := L m α β
  let ν := μ.map exp
  let : IsProbabilityMeasure μ := isProb ha hb m
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff measurable_exp.aemeasurable).mpr inferInstance
  have push : HasLaw exp ν μ := hasLaw_map measurable_exp.aemeasurable
  have loglaw : HasLaw log μ ν := by
    refine ⟨measurable_log.aemeasurable, ?_⟩
    change (μ.map exp).map log = μ
    rw [Measure.map_map measurable_log measurable_exp, show log ∘ exp = id by funext x; simp,
      Measure.map_id]
  refine ⟨(⟨μ, inferInstance⟩, ⟨ν, inferInstance⟩), rfl, parametrization ha hb m, ?_⟩
  intro Ω _ P _ Y
  constructor
  · constructor
    · intro h
      have pos : ∀ᵐ x ∂ν, 0 < x := (push.ae_iff (by fun_prop : Measurable (fun x : ℝ => 0 < x))).mp
        (ae_of_all _ exp_pos)
      exact ⟨(h.ae_iff (by fun_prop)).mpr pos, loglaw.fun_comp h⟩
    · rintro ⟨hy, hlog⟩
      exact (push.fun_comp hlog).congr (hy.mono (fun ω h => (exp_log h).symm))
  · intro h
    change HasLaw Y ν P at h
    constructor
    · intro y hy
      have yp := (exp_pos m).trans_le hy
      have mz : m ≤ log y := by simpa using log_le_log (exp_pos m) hy
      rw [h.measureReal_eq (p := fun x => y < x) measurableSet_Ioi,
        ← push.measureReal_eq (p := fun x => y < x) measurableSet_Ioi]
      have e : {x : ℝ | y < exp x} = Ioi (log y) := by
        ext x; change y < exp x ↔ log y < x; nth_rewrite 1 [← exp_log yp]; rw [exp_lt_exp]
      rw [e, measureReal_def, upper_mass ha hb mz, ENNReal.toReal_ofReal (by positivity),
        rpow_def_of_pos (div_pos yp (exp_pos m)), log_div yp.ne' (exp_pos m).ne',
        log_exp, mul_comm (-α)]
    · intro y yp hy
      have zm : log y ≤ m := by simpa using log_le_log yp hy
      rw [h.measureReal_eq (p := fun x => x < y) measurableSet_Iio,
        ← push.measureReal_eq (p := fun x => x < y) measurableSet_Iio]
      have e : {x : ℝ | exp x < y} = Iio (log y) := by
        ext x; change exp x < y ↔ x < log y; nth_rewrite 1 [← exp_log yp]; rw [exp_lt_exp]
      have zero : μ {log y} = 0 := withDensity_absolutelyContinuous _ _ (measure_singleton _)
      have closed : μ (Iio (log y)) = μ (Iic (log y)) := by
        rw [← Iio_union_right, measure_union (Set.disjoint_left.mpr
          (fun _ hx hy => (mem_Iio.mp hx).ne (mem_singleton_iff.mp hy)))
          (measurableSet_singleton _), zero, add_zero]
      rw [e, measureReal_def, closed, lower_mass ha hb zm, ENNReal.toReal_ofReal (by positivity),
        rpow_def_of_pos (div_pos yp (exp_pos m)), log_div yp.ne' (exp_pos m).ne',
        log_exp, mul_comm β]

private noncomputable def waitingLaw (p : unitInterval) (hp : 0 < (p : ℝ)) : geometricData p := by
  let t := (p : ℝ)
  let q := 1 - t
  have q0 : 0 ≤ q := sub_nonneg.mpr p.2.2
  have q1 : q < 1 := by dsimp [q, t]; linarith
  have hnorm : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg q0]
  have pn : p ≠ 0 := by intro h; subst p; norm_num at hp
  have sum : HasSum (fun n : ℕ => q^n*t*((n:ℝ)+1)) (1/t) := by
    have h := ((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).add
      (hasSum_geometric_of_lt_one q0 q1)).mul_right t
    convert h using 1
    · funext n; ring
    · dsimp [q, t]; rw [sub_sub_cancel]; field_simp [hp.ne']; ring
  let μ := positiveGeometricMeasure p
  have S : Measurable (Nat.succ : ℕ → ℕ) := Measurable.of_discrete
  have hi : Integrable (fun n : ℕ => (n : ℝ) + 1) (geometricMeasure p) := by
    rw [integrable_geometricMeasure_iff pn]
    convert sum.summable using 2 with n
    simp [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1),q,t]
  have ed := (hasSum_integral_geometricMeasure pn hi).unique sum
  let : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff S.aemeasurable).mpr inferInstance
  refine ⟨⟨μ, inferInstance⟩, rfl, ?_, ?_, ?_, ?_⟩
  · change ((geometricMeasure p).map Nat.succ).real {0} = 0
    rw [measureReal_def, Measure.map_apply S (measurableSet_singleton _)]
    rw [show Nat.succ ⁻¹' ({0} : Set ℕ) = ∅ by ext n; simp, measure_empty, ENNReal.toReal_zero]
  · intro n hn; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    change ((geometricMeasure p).map Nat.succ).real {k+1} = _
    rw [measureReal_def, Measure.map_apply S (measurableSet_singleton _)]
    have eq : Nat.succ ⁻¹' ({k+1} : Set ℕ) = {k} := by ext x; simp
    rw [eq, geometricMeasure_singleton pn, ENNReal.toReal_ofReal (geometricMeasure_nonneg _ _)]
    simp
  · change Integrable (fun n : ℕ => (n : ℝ)) ((geometricMeasure p).map Nat.succ)
    apply (integrable_map_measure (by fun_prop) S.aemeasurable).mpr
    simpa [Function.comp_def] using hi
  · change (∫ n : ℕ, (n : ℝ) ∂(geometricMeasure p).map Nat.succ) = _
    rw [integral_map S.aemeasurable (by fun_prop)]
    simpa using ed

/-- **Asymmetric Laplace and double Pareto distributions.**
For real $m$ and positive rates $\alpha,\beta$, let $c=\alpha\beta/(\alpha+\beta)$.
The Laplace law has density $c\exp(-\alpha(x-m))$ for $x\ge m$ and
$c\exp(-\beta(m-x))$ for $x<m$. Equal rates are allowed; unequal rates give the
asymmetric case. The same law is $\mathrm{AL}(m,a,\sigma)$ for
$a=1/\alpha-1/\beta$ and $\sigma=\sqrt{2/(\alpha\beta)}$.

A real random variable $Y$ has the double Pareto law if and only if $Y>0$
almost surely and $\log Y$ has this Laplace law. With junction $M=\exp m$, the
strict upper tail at $y\ge M$ is $\frac{\beta}{\alpha+\beta}(y/M)^{-\alpha}$;
the strict lower tail at $0<y\le M$ is $\frac{\alpha}{\alpha+\beta}(y/M)^\beta$.

For each $0<p<1$, the auxiliary geometric law is supported on the positive
integers. Its mass at $n\ge1$ is $(1-p)^{n-1}p$, and its mean is $1/p$.
At the junction the two strict tails have respective masses $\beta/(\alpha+\beta)$
and $\alpha/(\alpha+\beta)$; there is no atom there.

Source: A. A. Toda, “Incomplete market dynamics and cross-sectional distributions”,
*Journal of Economic Theory* 154 (2014), 310–348, https://doi.org/10.1016/j.jet.2014.09.015.
In the author's version of 4 February 2015, see §5.1, (5.1)–(5.4), and the
Appendix proof of Theorem 5.1 for the geometric law. Equation (5.1) calls $M$
the mode; here it is the junction, including when $0<\beta<1$. -/
public noncomputable def asymmetricLaplace_doublePareto_distributions
    (m α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    distributionData m α β ×
      ((p : unitInterval) → 0 < (p : ℝ) → (p : ℝ) < 1 → geometricData p) :=
  ⟨continuousData m α β hα hβ, fun p hp _ => waitingLaw p hp⟩

end MathlibExt.Economics.AsymmetricLaplaceWanted
