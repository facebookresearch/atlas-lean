/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith

/-!
# Multivariate Bernoulli laws in centroid–dispersion form

A law on binary vectors `x : ι → Bool` over a finite index set `ι` (the bits `false` and `true`
read as `0` and `1`) is given by a centroid `μ : ι → Bool` and dispersions `ε : ι → [0, 1]`: the
coordinates are independent and coordinate `j` differs from `μ j` with probability `ε j`. The
probability of `x` is

$$f(x) = \prod_{j \in \iota}
  \varepsilon_j^{|x_j - \mu_j|} (1 - \varepsilon_j)^{1 - |x_j - \mu_j|}.$$

Finite mixtures of these laws, with mixing proportions given by a probability mass function on the
components, form the multivariate Bernoulli mixture model of PPanGGOLiN (Gautreau et al., PLoS
Comput. Biol. 16(3), e1007732, 2020) for gene presence/absence patterns.

## Main definitions

* `centroidBernoulliWeight μ ε x`: the product formula above, for any real dispersions.
* `centroidBernoulli μ ε`: the product over `j` of the Bernoulli laws `Ber(!μ j, μ j, ε j)`.
* `centroidBernoulliMixture π μ ε`: the mixture `∑ k, π k • centroidBernoulli (μ k) (ε k)`.
* `centroidBernoulliMixtureJoint π μ ε`: the joint law of a component `k` drawn from `π` and a
  vector drawn from `centroidBernoulli (μ k) (ε k)`.
* `centroidBernoulliMixtureSample n π μ ε`: the law of `n` independent vectors drawn from the
  mixture.

## Main results

* `centroidBernoulli_real_singleton`, `centroidBernoulliMixture_real_singleton` and
  `centroidBernoulliMixtureSample_real_singleton`: the probability of one vector is the product
  formula, the mixture of product formulas, and for a sample the product over its vectors.
* `map_eval_centroidBernoulli`, `centroidBernoulli_real_eval_eq_true` and
  `iIndepFun_centroidBernoulli`: coordinate `j` has the law `Ber(!μ j, μ j, ε j)`, so it equals
  `true` with probability `1 - ε j` if `μ j = true` and `ε j` if `μ j = false`, and the
  coordinates are independent.
* `centroidBernoulliWeight_le_centroid` and `centroidBernoulliWeight_lt_centroid`: if every
  `ε j ≤ 1 / 2`, then the centroid is a most probable vector, and if every `ε j < 1 / 2`, then
  every other vector is strictly less probable.
* `exists_centroidBernoulli_eq`: every product of Bernoulli laws on `ι → Bool` is a
  centroid–dispersion law with all dispersions at most `1 / 2`.
* `centroidBernoulli_inj`: if all dispersions of two centroid–dispersion laws are below `1 / 2`,
  then the laws are equal exactly when their centroids and dispersions are.
* `centroidBernoulliMixtureJoint_real_singleton` and
  `centroidBernoulliMixtureJoint_real_univ_prod`: the joint law gives `(k, x)` the probability
  `π k * f_k(x)`, and its second marginal is the mixture.
-/

@[expose] public section

open MeasureTheory unitInterval
open scoped ENNReal

namespace ProbabilityTheory

variable {ι κ : Type*} [Fintype ι]

/-! ## The product formula -/

/-- **Centroid–dispersion multivariate Bernoulli probability.** For a centroid `μ : ι → Bool`,
real dispersions `ε : ι → ℝ` and a binary vector `x : ι → Bool` over a finite index set `ι`, with
`false` and `true` read as `0` and `1` and `|x_j - μ_j| = (x j ^^ μ j).toNat` the indicator that
`x j ≠ μ j`, this is

$$f(x) = \prod_{j \in \iota}
  \varepsilon_j^{|x_j - \mu_j|} (1 - \varepsilon_j)^{1 - |x_j - \mu_j|}.$$

It is defined for every real `ε`.

Source: G. Gautreau, A. Bazin, M. Gachet, et al., "PPanGGOLiN: depicting microbial diversity via
a partitioned pangenome graph", PLoS Comput. Biol. 16(3) (2020), e1007732, Materials and Methods,
"Modeling the P/A matrix via a multivariate Bernoulli Mixture Model", first display. -/
noncomputable def centroidBernoulliWeight (μ : ι → Bool) (ε : ι → ℝ) (x : ι → Bool) : ℝ :=
  ∏ j, ε j ^ (x j ^^ μ j).toNat * (1 - ε j) ^ (1 - (x j ^^ μ j).toNat)

/-- **The product formula as a product of cases.** For a centroid `μ`, real dispersions `ε` and a
binary vector `x` over a finite index set, `centroidBernoulliWeight μ ε x` is the product over `j`
of `1 - ε j` when `x j = μ j` and of `ε j` when `x j ≠ μ j`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Modeling the P/A matrix via a multivariate Bernoulli Mixture Model", first display. -/
theorem centroidBernoulliWeight_eq_prod_ite (μ : ι → Bool) (ε : ι → ℝ) (x : ι → Bool) :
    centroidBernoulliWeight μ ε x = ∏ j, if x j = μ j then 1 - ε j else ε j := by
  refine Finset.prod_congr rfl fun j _ => ?_
  cases x j <;> cases μ j <;> simp

/-- **The centroid is a most probable vector.** Let `μ` be a centroid and `ε` real dispersions
over a finite index set with `0 ≤ ε j ≤ 1 / 2` for every `j`. Then every binary vector `x`
satisfies `centroidBernoulliWeight μ ε x ≤ centroidBernoulliWeight μ ε μ`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Modeling the P/A matrix via a multivariate Bernoulli Mixture Model" (centroids as the most
probable binary states, dispersions in `[0, 1/2]`). -/
theorem centroidBernoulliWeight_le_centroid {μ : ι → Bool} {ε : ι → ℝ} (h0 : ∀ j, 0 ≤ ε j)
    (h1 : ∀ j, ε j ≤ 1 / 2) (x : ι → Bool) :
    centroidBernoulliWeight μ ε x ≤ centroidBernoulliWeight μ ε μ := by
  rw [centroidBernoulliWeight_eq_prod_ite, centroidBernoulliWeight_eq_prod_ite]
  refine Finset.prod_le_prod₀ (fun j _ => ?_) (fun j _ => ?_)
  · split_ifs <;> linarith [h0 j, h1 j]
  · simp only [↓reduceIte]
    split_ifs <;> linarith [h0 j, h1 j]

/-- **The centroid is the unique most probable vector.** Let `μ` be a centroid and `ε` real
dispersions over a finite index set with `0 ≤ ε j < 1 / 2` for every `j`. Then every binary vector
`x ≠ μ` satisfies `centroidBernoulliWeight μ ε x < centroidBernoulliWeight μ ε μ`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Modeling the P/A matrix via a multivariate Bernoulli Mixture Model" (centroids as the most
probable binary states). -/
theorem centroidBernoulliWeight_lt_centroid {μ : ι → Bool} {ε : ι → ℝ} (h0 : ∀ j, 0 ≤ ε j)
    (h1 : ∀ j, ε j < 1 / 2) {x : ι → Bool} (hx : x ≠ μ) :
    centroidBernoulliWeight μ ε x < centroidBernoulliWeight μ ε μ := by
  classical
  obtain ⟨j₀, hj₀⟩ : ∃ j, x j ≠ μ j := by
    by_contra h
    push Not at h
    exact hx (funext h)
  rw [centroidBernoulliWeight_eq_prod_ite, centroidBernoulliWeight_eq_prod_ite,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
  simp only [hj₀, ↓reduceIte]
  have hle : ∏ j ∈ Finset.univ.erase j₀, (if x j = μ j then 1 - ε j else ε j) ≤
      ∏ j ∈ Finset.univ.erase j₀, (1 - ε j) := by
    refine Finset.prod_le_prod₀ (fun j _ => ?_) (fun j _ => ?_)
    · split_ifs <;> linarith [h0 j, h1 j]
    · split_ifs <;> linarith [h0 j, h1 j]
  have hpos : 0 < ∏ j ∈ Finset.univ.erase j₀, (1 - ε j) :=
    Finset.prod_pos fun j _ => by linarith [h1 j]
  calc ε j₀ * ∏ j ∈ Finset.univ.erase j₀, (if x j = μ j then 1 - ε j else ε j)
      ≤ ε j₀ * ∏ j ∈ Finset.univ.erase j₀, (1 - ε j) :=
        mul_le_mul_of_nonneg_left hle (h0 j₀)
    _ < (1 - ε j₀) * ∏ j ∈ Finset.univ.erase j₀, (1 - ε j) :=
        mul_lt_mul_of_pos_right (by linarith [h1 j₀]) hpos

/-! ## The law -/

/-- **Centroid–dispersion multivariate Bernoulli law.** For a centroid `μ : ι → Bool` and
dispersions `ε : ι → [0, 1]` over a finite index set `ι`, this is the product measure on
`ι → Bool` of the Bernoulli laws `Ber(!μ j, μ j, ε j)`, `j : ι`, where `Ber(x, y, p)` gives mass
`p` to `x` and mass `1 - p` to `y`:
`Measure.pi fun j => bernoulliMeasure (!μ j) (μ j) (ε j)`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Modeling the P/A matrix via a multivariate Bernoulli Mixture Model" (`ε_kj` is the dispersion
around the centroid `μ_kj`). -/
noncomputable def centroidBernoulli (μ : ι → Bool) (ε : ι → I) : Measure (ι → Bool) :=
  Measure.pi fun j => bernoulliMeasure (!μ j) (μ j) (ε j)

/-- **A centroid–dispersion law is a probability measure.** For a centroid `μ` and dispersions
`ε : ι → [0, 1]` over a finite index set, `centroidBernoulli μ ε` is a probability measure.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Modeling the P/A matrix via a multivariate Bernoulli Mixture Model". -/
instance (μ : ι → Bool) (ε : ι → I) : IsProbabilityMeasure (centroidBernoulli μ ε) := by
  unfold centroidBernoulli
  infer_instance

private theorem bernoulliMeasure_real_singleton (m b : Bool) (p : I) :
    (bernoulliMeasure (!m) m p).real {b} = if b = m then 1 - (p : ℝ) else p := by
  rw [bernoulliMeasure_real_apply p (measurableSet_singleton b)]
  cases m <;> cases b <;> simp [coe_symm_eq]

/-- **Probability of one vector under a centroid–dispersion law.** For a centroid `μ`,
dispersions `ε : ι → [0, 1]` and a binary vector `x` over a finite index set, the law
`centroidBernoulli μ ε` gives `{x}` the probability `centroidBernoulliWeight μ ε x`, that is
$\prod_{j} \varepsilon_j^{|x_j - \mu_j|} (1 - \varepsilon_j)^{1 - |x_j - \mu_j|}$.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Modeling the P/A matrix via a multivariate Bernoulli Mixture Model", first display. -/
theorem centroidBernoulli_real_singleton (μ : ι → Bool) (ε : ι → I) (x : ι → Bool) :
    (centroidBernoulli μ ε).real {x} = centroidBernoulliWeight μ (fun j => (ε j : ℝ)) x := by
  rw [centroidBernoulliWeight_eq_prod_ite, measureReal_def, centroidBernoulli,
    Measure.pi_singleton, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← measureReal_def, bernoulliMeasure_real_singleton]

/-- **Coordinate law of a centroid–dispersion law.** For a centroid `μ`, dispersions
`ε : ι → [0, 1]` over a finite index set and an index `j`, the image of `centroidBernoulli μ ε`
under the coordinate map `x ↦ x j` is the Bernoulli law `Ber(!μ j, μ j, ε j)`, which gives mass
`ε j` to `!μ j` and mass `1 - ε j` to `μ j`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Modeling the P/A matrix via a multivariate Bernoulli Mixture Model". -/
theorem map_eval_centroidBernoulli (μ : ι → Bool) (ε : ι → I) (j : ι) :
    (centroidBernoulli μ ε).map (Function.eval j) = bernoulliMeasure (!μ j) (μ j) (ε j) :=
  (measurePreserving_eval (fun j => bernoulliMeasure (!μ j) (μ j) (ε j)) j).map_eq

/-- **Presence probability of one coordinate.** For a centroid `μ`, dispersions `ε : ι → [0, 1]`
over a finite index set and an index `j`, the law `centroidBernoulli μ ε` gives the event
`x j = true` the probability `1 - ε j` if `μ j = true` and `ε j` if `μ j = false`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Modeling the P/A matrix via a multivariate Bernoulli Mixture Model". -/
theorem centroidBernoulli_real_eval_eq_true (μ : ι → Bool) (ε : ι → I) (j : ι) :
    (centroidBernoulli μ ε).real {x | x j = true} = if μ j then 1 - (ε j : ℝ) else ε j := by
  have h : {x : ι → Bool | x j = true} =
      (Function.eval j : (ι → Bool) → Bool) ⁻¹' {true} := rfl
  have hm : Measurable (Function.eval j : (ι → Bool) → Bool) := measurable_pi_apply j
  rw [h, ← map_measureReal_apply hm (measurableSet_singleton true),
    map_eval_centroidBernoulli, bernoulliMeasure_real_singleton]
  cases μ j <;> simp

/-- **Independent coordinates.** For a centroid `μ` and dispersions `ε : ι → [0, 1]` over a
finite index set, the coordinate maps `x ↦ x j`, `j : ι`, are mutually independent under
`centroidBernoulli μ ε`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Modeling the P/A matrix via a multivariate Bernoulli Mixture Model" (product over genomes). -/
theorem iIndepFun_centroidBernoulli (μ : ι → Bool) (ε : ι → I) :
    iIndepFun (fun j (x : ι → Bool) => x j) (centroidBernoulli μ ε) :=
  iIndepFun_pi (X := fun _ (b : Bool) => b) fun _ => aemeasurable_id

/-- **Products of Bernoulli laws in centroid–dispersion form.** For success probabilities
`p : ι → [0, 1]` over a finite index set, let `μ j = true` if `1 / 2 ≤ p j` and `false`
otherwise, and let `ε j = 1 - p j` if `1 / 2 ≤ p j` and `ε j = p j` otherwise. Then every
`ε j ≤ 1 / 2`, and the product of the Bernoulli laws `Ber(true, false, p j)` (coordinate `j`
equal to `true` with probability `p j`) is `centroidBernoulli μ ε`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Modeling the P/A matrix via a multivariate Bernoulli Mixture Model" (`ε_k ∈ [0, 1/2]^N`). -/
theorem exists_centroidBernoulli_eq (p : ι → I) :
    ∃ μ : ι → Bool, ∃ ε : ι → I, (∀ j, (ε j : ℝ) ≤ 1 / 2) ∧
      Measure.pi (fun j => bernoulliMeasure true false (p j)) = centroidBernoulli μ ε := by
  classical
  refine ⟨fun j => decide ((1 / 2 : ℝ) ≤ p j), fun j => if (1 / 2 : ℝ) ≤ p j then σ (p j) else p j,
    fun j => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · rw [coe_symm_eq]; linarith
    · linarith
  · unfold centroidBernoulli
    congr 1
    funext j
    by_cases h : (1 / 2 : ℝ) ≤ p j
    · simp only [h, decide_true, Bool.not_true, ↓reduceIte, bernoulliMeasure_def, symm_symm]
      exact add_comm _ _
    · simp only [h, decide_false, Bool.not_false, ↓reduceIte]

/-- **Identifiability of the centroid–dispersion form.** Let `μ, μ'` be centroids and
`ε, ε' : ι → [0, 1]` dispersions over a finite index set with `ε j < 1 / 2` and `ε' j < 1 / 2`
for every `j`. Then `centroidBernoulli μ ε = centroidBernoulli μ' ε'` if and only if `μ = μ'`
and `ε = ε'`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Modeling the P/A matrix via a multivariate Bernoulli Mixture Model" (centroids as the most
probable binary states). -/
theorem centroidBernoulli_inj {μ μ' : ι → Bool} {ε ε' : ι → I} (h : ∀ j, (ε j : ℝ) < 1 / 2)
    (h' : ∀ j, (ε' j : ℝ) < 1 / 2) :
    centroidBernoulli μ ε = centroidBernoulli μ' ε' ↔ μ = μ' ∧ ε = ε' := by
  constructor
  · intro heq
    have key : ∀ j, (if μ j then 1 - (ε j : ℝ) else ε j) = if μ' j then 1 - (ε' j : ℝ) else ε' j :=
      fun j => by rw [← centroidBernoulli_real_eval_eq_true, ← centroidBernoulli_real_eval_eq_true,
        heq]
    have hμ : μ = μ' := by
      funext j
      have hk := key j
      split_ifs at hk with h1 h2 h2
      · rw [h1, h2]
      · exfalso; linarith [h j, h' j]
      · exfalso; linarith [h j, h' j]
      · rw [Bool.not_eq_true] at h1 h2; rw [h1, h2]
    subst hμ
    refine ⟨rfl, funext fun j => Subtype.ext ?_⟩
    have hk := key j
    split_ifs at hk <;> linarith
  · rintro ⟨rfl, rfl⟩
    rfl

/-! ## Mixtures -/

/-- **Finite mixture of centroid–dispersion multivariate Bernoulli laws.** For mixing proportions
`π`, a probability mass function on a finite set `κ` of components, centroids `μ : κ → ι → Bool`
and dispersions `ε : κ → ι → [0, 1]`, this is the measure on `ι → Bool`
`∑ k, π k • centroidBernoulli (μ k) (ε k)`, written as `Measure.sum` over `κ`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Modeling the P/A matrix via a multivariate Bernoulli Mixture Model", first display. -/
noncomputable def centroidBernoulliMixture (π : PMF κ) (μ : κ → ι → Bool) (ε : κ → ι → I) :
    Measure (ι → Bool) :=
  Measure.sum fun k => π k • centroidBernoulli (μ k) (ε k)

/-- **Mass of a set under a mixture.** For mixing proportions `π` on a finite set of components,
centroids `μ k`, dispersions `ε k : ι → [0, 1]` and a set `s` of binary vectors, the mixture gives
`s` the mass `∑ k, π k * centroidBernoulli (μ k) (ε k) s`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Modeling the P/A matrix via a multivariate Bernoulli Mixture Model", first display. -/
theorem centroidBernoulliMixture_apply [Fintype κ] (π : PMF κ) (μ : κ → ι → Bool) (ε : κ → ι → I)
    (s : Set (ι → Bool)) :
    centroidBernoulliMixture π μ ε s = ∑ k, π k * centroidBernoulli (μ k) (ε k) s := by
  rw [centroidBernoulliMixture, Measure.sum_apply_of_countable, tsum_fintype]
  rfl

/-- **A mixture is a probability measure.** For mixing proportions `π` on a finite set of
components, centroids `μ k` and dispersions `ε k : ι → [0, 1]`, `centroidBernoulliMixture π μ ε`
is a probability measure.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Modeling the P/A matrix via a multivariate Bernoulli Mixture Model". -/
instance [Finite κ] (π : PMF κ) (μ : κ → ι → Bool) (ε : κ → ι → I) :
    IsProbabilityMeasure (centroidBernoulliMixture π μ ε) := by
  have := Fintype.ofFinite κ
  constructor
  rw [centroidBernoulliMixture_apply]
  simp only [measure_univ, mul_one]
  have h := π.tsum_coe
  rwa [tsum_fintype] at h

/-- **Probability of one vector under a mixture.** For mixing proportions `π` on a finite set of
components, centroids `μ k` and dispersions `ε k : ι → [0, 1]`, the mixture gives the binary vector
`x` the probability
$$\sum_{k} \pi_k \prod_{j} \varepsilon_{kj}^{|x_j - \mu_{kj}|}
  (1 - \varepsilon_{kj})^{1 - |x_j - \mu_{kj}|}.$$

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Modeling the P/A matrix via a multivariate Bernoulli Mixture Model", first display. -/
theorem centroidBernoulliMixture_real_singleton [Fintype κ] (π : PMF κ) (μ : κ → ι → Bool)
    (ε : κ → ι → I) (x : ι → Bool) :
    (centroidBernoulliMixture π μ ε).real {x} =
      ∑ k, (π k).toReal * centroidBernoulliWeight (μ k) (fun j => (ε k j : ℝ)) x := by
  rw [measureReal_def, centroidBernoulliMixture_apply,
    ENNReal.toReal_sum fun k _ => ENNReal.mul_ne_top (PMF.apply_ne_top π k) (measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ENNReal.toReal_mul, ← measureReal_def, centroidBernoulli_real_singleton]

/-- **Law of an independent sample from a mixture.** For a sample size `n`, mixing proportions `π`
on a set `κ` of components, centroids `μ k` and dispersions `ε k : ι → [0, 1]`, this is the
product measure on `Fin n → ι → Bool` of `n` copies of `centroidBernoulliMixture π μ ε`:
`Measure.pi fun _ : Fin n => centroidBernoulliMixture π μ ε`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Modeling the P/A matrix via a multivariate Bernoulli Mixture Model" (independent and identically
distributed rows). -/
noncomputable def centroidBernoulliMixtureSample (n : ℕ) (π : PMF κ) (μ : κ → ι → Bool)
    (ε : κ → ι → I) : Measure (Fin n → ι → Bool) :=
  Measure.pi fun _ : Fin n => centroidBernoulliMixture π μ ε

/-- **A sample law is a probability measure.** For a sample size `n`, mixing proportions `π` on
a finite set of components, centroids `μ k` and dispersions `ε k : ι → [0, 1]`,
`centroidBernoulliMixtureSample n π μ ε` is a probability measure.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Modeling the P/A matrix via a multivariate Bernoulli Mixture Model". -/
instance [Finite κ] (n : ℕ) (π : PMF κ) (μ : κ → ι → Bool) (ε : κ → ι → I) :
    IsProbabilityMeasure (centroidBernoulliMixtureSample n π μ ε) := by
  unfold centroidBernoulliMixtureSample
  infer_instance

/-- **Probability of one sample.** For a sample size `n`, mixing proportions `π` on a finite set
of components, centroids `μ k`, dispersions `ε k : ι → [0, 1]` and binary vectors
`X : Fin n → ι → Bool`, the sample law gives `{X}` the probability
$$\prod_{i < n} \sum_{k} \pi_k \prod_{j} \varepsilon_{kj}^{|X_{ij} - \mu_{kj}|}
  (1 - \varepsilon_{kj})^{1 - |X_{ij} - \mu_{kj}|}.$$

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Modeling the P/A matrix via a multivariate Bernoulli Mixture Model" and "Selection of the
optimal number of partitions (K)" (log-likelihood display). -/
theorem centroidBernoulliMixtureSample_real_singleton [Fintype κ] (n : ℕ) (π : PMF κ)
    (μ : κ → ι → Bool) (ε : κ → ι → I) (X : Fin n → ι → Bool) :
    (centroidBernoulliMixtureSample n π μ ε).real {X} =
      ∏ i, ∑ k, (π k).toReal * centroidBernoulliWeight (μ k) (fun j => (ε k j : ℝ)) (X i) := by
  rw [measureReal_def, centroidBernoulliMixtureSample, Measure.pi_singleton, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← measureReal_def, centroidBernoulliMixture_real_singleton]

/-! ## The joint law of component and vector -/

variable [MeasurableSpace κ]

/-- **Joint law of component and vector in a mixture.** For mixing proportions `π` on a set `κ`
of components with a measurable structure, centroids `μ k` and dispersions `ε k : ι → [0, 1]`,
this is the measure on `κ × (ι → Bool)`
`∑ k, π k • (Measure.dirac k).prod (centroidBernoulli (μ k) (ε k))`, written as `Measure.sum`
over `κ`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Modeling the P/A matrix via a multivariate Bernoulli Mixture Model" and "Partitioning of the P/A
matrix" (partition variables `Z_i`). -/
noncomputable def centroidBernoulliMixtureJoint (π : PMF κ) (μ : κ → ι → Bool) (ε : κ → ι → I) :
    Measure (κ × (ι → Bool)) :=
  Measure.sum fun k => π k • (Measure.dirac k).prod (centroidBernoulli (μ k) (ε k))

/-- **Mass of a rectangle under the joint law.** For mixing proportions `π` on a finite set of
components, centroids `μ k`, dispersions `ε k : ι → [0, 1]`, a set `s` of components and a set
`t` of binary vectors, the joint law gives `s ×ˢ t` the mass
`∑ k, π k * (Measure.dirac k s * centroidBernoulli (μ k) (ε k) t)`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Modeling the P/A matrix via a multivariate Bernoulli Mixture Model". -/
theorem centroidBernoulliMixtureJoint_apply_prod [Fintype κ] (π : PMF κ) (μ : κ → ι → Bool)
    (ε : κ → ι → I) (s : Set κ) (t : Set (ι → Bool)) :
    centroidBernoulliMixtureJoint π μ ε (s ×ˢ t) =
      ∑ k, π k * (Measure.dirac k s * centroidBernoulli (μ k) (ε k) t) := by
  rw [centroidBernoulliMixtureJoint, Measure.sum_apply_of_countable, tsum_fintype]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_apply, Measure.prod_prod, smul_eq_mul]

/-- **Joint probability of a component and a vector.** For mixing proportions `π` on a finite set
of components, centroids `μ k`, dispersions `ε k : ι → [0, 1]`, a component `k` and a binary
vector `x`, the joint law gives `{k} ×ˢ {x}` the probability
`π k * centroidBernoulliWeight (μ k) (ε k) x`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Modeling the P/A matrix via a multivariate Bernoulli Mixture Model", first display. -/
theorem centroidBernoulliMixtureJoint_real_singleton [Finite κ] [MeasurableSingletonClass κ]
    (π : PMF κ) (μ : κ → ι → Bool) (ε : κ → ι → I) (k : κ) (x : ι → Bool) :
    (centroidBernoulliMixtureJoint π μ ε).real ({k} ×ˢ {x}) =
      (π k).toReal * centroidBernoulliWeight (μ k) (fun j => (ε k j : ℝ)) x := by
  classical
  have := Fintype.ofFinite κ
  rw [measureReal_def, centroidBernoulliMixtureJoint_apply_prod,
    Finset.sum_eq_single k (fun k' _ hk' => by
      rw [Measure.dirac_apply, Set.indicator_of_notMem (by simpa using hk'), zero_mul, mul_zero])
      (by simp),
    Measure.dirac_apply_of_mem rfl, one_mul, ENNReal.toReal_mul, ← measureReal_def,
    centroidBernoulli_real_singleton]

/-- **The second marginal of the joint law is the mixture.** For mixing proportions `π` on a
finite set of components, centroids `μ k`, dispersions `ε k : ι → [0, 1]` and a set `t` of binary
vectors, the joint law gives `univ ×ˢ t` the probability that the mixture gives `t`.

Source: Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods,
"Modeling the P/A matrix via a multivariate Bernoulli Mixture Model", first display. -/
theorem centroidBernoulliMixtureJoint_real_univ_prod [Finite κ] (π : PMF κ)
    (μ : κ → ι → Bool) (ε : κ → ι → I) (t : Set (ι → Bool)) :
    (centroidBernoulliMixtureJoint π μ ε).real (Set.univ ×ˢ t) =
      (centroidBernoulliMixture π μ ε).real t := by
  have := Fintype.ofFinite κ
  rw [measureReal_def, measureReal_def, centroidBernoulliMixtureJoint_apply_prod,
    centroidBernoulliMixture_apply]
  simp only [measure_univ, one_mul]

end ProbabilityTheory
