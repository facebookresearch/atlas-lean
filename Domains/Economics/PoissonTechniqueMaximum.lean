/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic

@[expose] public section

/-!
# Efficiency of the best of a Poisson number of techniques

On a probability space, let `N` have the Poisson law of mean `M > 0`, and let the
nonnegative random variables `X k` be mutually independent, independent of `N` as an entire
sequence, and share a common probability law `ν` with distribution function `G`. For every
real `q ≥ 0`, the probability that the maximum of the first `N` samples lies below `q` is
`exp (-M * (1 - G q))`.

The proof pushes the event forward along the joint map `ω ↦ (N ω, fun k => X k ω)` to a
countable disjoint union of rectangles in `ℕ × (ℕ → ℝ≥0)`, where independence of `N` from
the whole sequence splits each fiber and mutual independence of the samples turns the
sequence fiber into a power of the one-sample probability. Summing the resulting
Poisson-weighted series gives the exponential.

## Main results

* `Domains.Economics.PoissonTechniqueMaximum.poissonTechniqueMaximum_cdf`: the
  distribution function of the running maximum of the first `N` samples.

## References

* Source: E. Oberfield, "A theory of input–output architecture", Econometrica 86(2):559–589,
  2018, https://doi.org/10.3982/ECTA10731, Section 3, equations (11)–(12), pp. 572–573.
-/

namespace Domains.Economics.PoissonTechniqueMaximum

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The Poisson-weighted power series evaluates in closed form: weighting the Poisson(`a`)
probabilities by `c ^ n` sums to `Real.exp (-a * (1 - c))`. -/
private theorem poissonWeightedSum (a c : ℝ) :
    ∑' n : ℕ, (Real.exp (-a) * a ^ n / (n.factorial : ℝ)) * c ^ n
      = Real.exp (-a * (1 - c)) := by
  have hsum : HasSum (fun n : ℕ => (a * c) ^ n / (n.factorial : ℝ)) (Real.exp (a * c)) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (a * c)
    rw [Real.exp_eq_exp_ℝ]
    exact h
  have hterm : ∀ n : ℕ, (Real.exp (-a) * a ^ n / (n.factorial : ℝ)) * c ^ n
      = Real.exp (-a) * ((a * c) ^ n / (n.factorial : ℝ)) := by
    intro n
    ring
  rw [tsum_congr hterm, tsum_mul_left, hsum.tsum_eq, ← Real.exp_add]
  congr 1
  ring

/-- The probability that the running maximum lies below `q` splits over the values of `N`
into Poisson weights times powers of the one-sample probability. -/
private theorem measure_Xstar_le_eq_tsum
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M : ℝ≥0) (N : Ω → ℕ) (X : ℕ → Ω → ℝ≥0)
    (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (hN : HasLaw N (poissonMeasure M) μ)
    (hX : ∀ k : ℕ, HasLaw (X k) ν μ)
    (h_indep : iIndepFun X μ)
    (hN_indep : IndepFun N (fun ω k => X k ω) μ)
    (q : ℝ) (hq : 0 ≤ q) :
    μ {ω | (((Finset.range (N ω)).sup (fun k => X k ω) : ℝ≥0) : ℝ) ≤ q}
      = ∑' n : ℕ, poissonMeasure M {n} * (ν {x : ℝ≥0 | (x : ℝ) ≤ q}) ^ n := by
  set A : Set ℝ≥0 := {x : ℝ≥0 | (x : ℝ) ≤ q} with hA_def
  have hA_meas : MeasurableSet A := measurable_coe_nnreal_real measurableSet_Iic
  have hJ_meas : AEMeasurable (fun ω => (N ω, fun k => X k ω)) μ :=
    hN.aemeasurable.prodMk (AEMeasurable.of_eval (fun k => (hX k).aemeasurable))
  set T : ℕ → Set (ℕ → ℝ≥0) :=
    fun n => {f | ∀ k ∈ Finset.range n, ((f k : ℝ≥0) : ℝ) ≤ q} with hT_def
  have hT_meas : ∀ n, MeasurableSet (T n) := by
    intro n
    have hTeq : T n = ⋂ k ∈ Finset.range n, (fun f : ℕ → ℝ≥0 => (f k : ℝ≥0)) ⁻¹' A := by
      ext f
      simp only [hT_def, hA_def, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
    rw [hTeq]
    have hcount : {b : ℕ | b ∈ Finset.range n}.Countable :=
      (Finset.finite_toSet (Finset.range n)).countable
    exact MeasurableSet.biInter hcount (fun k _ => (measurable_pi_apply k) hA_meas)
  set S : Set (ℕ × (ℕ → ℝ≥0)) :=
    {p | ∀ k ∈ Finset.range p.1, (((p.2 k : ℝ≥0)) : ℝ) ≤ q} with hS_def
  have hS_union : S = ⋃ n : ℕ, ({n} ×ˢ T n) := by
    ext ⟨n, f⟩
    simp only [hS_def, hT_def, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod,
      Set.mem_singleton_iff]
    constructor
    · intro h
      exact ⟨n, rfl, h⟩
    · rintro ⟨a, rfl, ha⟩
      exact ha
  have hS_meas : MeasurableSet S := by
    rw [hS_union]
    exact MeasurableSet.iUnion (fun n => (measurableSet_singleton n).prod (hT_meas n))
  have hdisj : Pairwise (Function.onFun Disjoint (fun n : ℕ => ({n} ×ˢ T n))) := by
    intro i j hij
    simp only [Function.onFun]
    rw [Set.disjoint_left]
    intro p hpi hpj
    simp only [Set.mem_prod, Set.mem_singleton_iff] at hpi hpj
    exact hij (hpi.1.symm.trans hpj.1)
  have hE_eq : {ω | (((Finset.range (N ω)).sup (fun k => X k ω) : ℝ≥0) : ℝ) ≤ q}
      = (fun ω => (N ω, fun k => X k ω)) ⁻¹' S := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hS_def]
    constructor
    · intro h k hk
      have hle : X k ω ≤ (Finset.range (N ω)).sup (fun k => X k ω) :=
        Finset.le_sup (f := fun k => X k ω) hk
      exact (NNReal.coe_le_coe.mpr hle).trans h
    · intro h
      have hsup : (Finset.range (N ω)).sup (fun k => X k ω) ≤ NNReal.mk q hq := by
        rw [Finset.sup_le_iff]
        intro k hk
        exact NNReal.coe_le_coe.mp (h k hk)
      calc (((Finset.range (N ω)).sup (fun k => X k ω) : ℝ≥0) : ℝ)
          ≤ (NNReal.mk q hq : ℝ) := NNReal.coe_le_coe.mpr hsup
        _ = q := rfl
  have hsplit : μ {ω | (((Finset.range (N ω)).sup (fun k => X k ω) : ℝ≥0) : ℝ) ≤ q}
      = ∑' n : ℕ, μ ((fun ω => (N ω, fun k => X k ω)) ⁻¹' ({n} ×ˢ T n)) := by
    rw [hE_eq, ← Measure.map_apply_of_aemeasurable hJ_meas hS_meas, hS_union,
      measure_iUnion hdisj (fun n => (measurableSet_singleton n).prod (hT_meas n))]
    exact tsum_congr (fun n =>
      Measure.map_apply_of_aemeasurable hJ_meas ((measurableSet_singleton n).prod (hT_meas n)))
  have hfactor : ∀ n : ℕ, μ ((fun ω => (N ω, fun k => X k ω)) ⁻¹' ({n} ×ˢ T n))
      = poissonMeasure M {n} * (ν A) ^ n := by
    intro n
    have hpre : (fun ω => (N ω, fun k => X k ω)) ⁻¹' ({n} ×ˢ T n)
        = N ⁻¹' {n} ∩ (fun ω k => X k ω) ⁻¹' (T n) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_inter_iff, Set.mem_singleton_iff]
    have hNn : μ (N ⁻¹' {n}) = poissonMeasure M {n} := by
      have h := Measure.map_apply_of_aemeasurable hN.aemeasurable (measurableSet_singleton n)
      rw [hN.map_eq] at h
      exact h.symm
    have hseq : μ ((fun ω k => X k ω) ⁻¹' (T n)) = (ν A) ^ n := by
      have hpre2 : (fun ω k => X k ω) ⁻¹' (T n)
          = ⋂ k ∈ Finset.range n, (X k) ⁻¹' A := by
        ext ω
        simp only [Set.mem_preimage, hT_def, hA_def, Set.mem_ofPred_eq, Set.mem_iInter]
      have hXk : ∀ k : ℕ, μ ((X k) ⁻¹' A) = ν A := by
        intro k
        have h := Measure.map_apply_of_aemeasurable (hX k).aemeasurable hA_meas
        rw [(hX k).map_eq] at h
        exact h.symm
      have hfac := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp h_indep)
        (Finset.range n) (fun k _ => hA_meas)
      rw [hpre2]
      calc μ (⋂ k ∈ Finset.range n, (X k) ⁻¹' A)
          = ∏ k ∈ Finset.range n, μ ((X k) ⁻¹' A) := hfac
        _ = (ν A) ^ n := by simp only [hXk, Finset.prod_const, Finset.card_range]
    rw [hpre, hN_indep.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton n) (hT_meas n),
      hNn, hseq]
  rw [hsplit]
  exact tsum_congr hfactor

/-- **Efficiency of the best of a Poisson number of techniques.** On a probability space,
let `N` have the Poisson law of mean `M > 0`, and let the nonnegative random variables
`X k` be mutually independent, independent of `N` as an entire sequence, and have a common
probability law `ν` with distribution function `G`. Then for every real `q ≥ 0`,
`Pr(Xstar ≤ q) = exp(-M * (1 - G(q)))`, where `Xstar` is the maximum of the first `N` samples.

The laws include almost-everywhere measurability. The samples take values in `ℝ≥0`;
`G` is the CDF of their law mapped to `ℝ`. Lean's `X k` represents the page's `X_{k+1}`.
The finite supremum over `Finset.range (N ω)` is zero when `N ω = 0`.

Source: E. Oberfield, "A theory of input–output architecture", Econometrica 86(2):559–589,
2018, https://doi.org/10.3982/ECTA10731, Section 3, equations (11)–(12), pp. 572–573. -/
public theorem poissonTechniqueMaximum_cdf
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M : ℝ≥0) (hM : 0 < M) (N : Ω → ℕ) (X : ℕ → Ω → ℝ≥0)
    (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (G : ℝ → ℝ)
    (hN : HasLaw N (poissonMeasure M) μ)
    (hX : ∀ k : ℕ, HasLaw (X k) ν μ)
    (hG : ∀ q : ℝ, G q = cdf (ν.map (fun x : ℝ≥0 => (x : ℝ))) q)
    (h_indep : iIndepFun X μ)
    (hN_indep : IndepFun N (fun ω k => X k ω) μ) :
    let Xstar : Ω → ℝ≥0 := fun ω => (Finset.range (N ω)).sup (fun k => X k ω)
    ∀ q : ℝ, 0 ≤ q →
      μ.real {ω | (Xstar ω : ℝ) ≤ q} = Real.exp (-(M : ℝ) * (1 - G q)) := by
  have _ := hM
  change ∀ q : ℝ, 0 ≤ q →
    μ.real {ω | (((Finset.range (N ω)).sup (fun k => X k ω) : ℝ≥0) : ℝ) ≤ q} =
      Real.exp (-(M : ℝ) * (1 - G q))
  intro q hq
  have hGq : G q = (ν.map (fun x : ℝ≥0 => (x : ℝ))).real (Set.Iic q) :=
    (hG q).trans (cdf_eq_real _ _)
  have hmap : ν {x : ℝ≥0 | (x : ℝ) ≤ q}
      = (ν.map (fun x : ℝ≥0 => (x : ℝ))) (Set.Iic q) :=
    (Measure.map_apply (μ := ν) measurable_coe_nnreal_real (measurableSet_Iic (a := q))).symm
  have hfin : (ν.map (fun x : ℝ≥0 => (x : ℝ))) (Set.Iic q) ≠ ⊤ := measure_ne_top _ _
  have hνA : ν {x : ℝ≥0 | (x : ℝ) ≤ q} = ENNReal.ofReal (G q) := by
    rw [hmap, hGq, Measure.real_def]
    exact (ENNReal.ofReal_toReal hfin).symm
  have hG_nonneg : 0 ≤ G q := by
    rw [hGq, Measure.real_def]
    exact ENNReal.toReal_nonneg
  have hνA_real : (ν {x : ℝ≥0 | (x : ℝ) ≤ q}).toReal = G q := by
    rw [hνA, ENNReal.toReal_ofReal hG_nonneg]
  have hterm_ne : ∀ n : ℕ,
      poissonMeasure M {n} * (ν {x : ℝ≥0 | (x : ℝ) ≤ q}) ^ n ≠ ⊤ := by
    intro n
    refine ENNReal.mul_ne_top (measure_ne_top _ _) ?_
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc (ν {x : ℝ≥0 | (x : ℝ) ≤ q}) ^ n ≤ 1 ^ n :=
            pow_le_pow_left₀ zero_le prob_le_one n
      _ = 1 := one_pow n
  have hENN := measure_Xstar_le_eq_tsum μ M N X ν hN hX h_indep hN_indep q hq
  have hterm : ∀ n : ℕ, (poissonMeasure M {n} * (ν {x : ℝ≥0 | (x : ℝ) ≤ q}) ^ n).toReal
      = (Real.exp (-(M : ℝ)) * (M : ℝ) ^ n / (n.factorial : ℝ)) * (G q) ^ n := by
    intro n
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, hνA_real, ← Measure.real_def,
      poissonMeasure_real_singleton]
  rw [Measure.real_def, hENN, ENNReal.tsum_toReal_eq hterm_ne, tsum_congr hterm]
  exact poissonWeightedSum (M : ℝ) (G q)

end Domains.Economics.PoissonTechniqueMaximum
