/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.CentroidBernoulli
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Tests for multivariate Bernoulli laws in centroid–dispersion form

Two coordinates, the centroid `μ₀ = (1, 0)` and the asymmetric dispersions `ε₀ = (1/5, 1/3)`:

* the product formula gives `(1, 0) ↦ 8/15`, `(0, 1) ↦ 1/15` and `(1, 1) ↦ 4/15`, and not the
  value `2/15` of a law that swaps `ε` and `1 - ε`;
* the law gives `{(1, 1)}` the probability `4/15`, the coordinate events `x 0 = 1` and `x 1 = 1`
  the probabilities `4/5` and `1/3` (not `2/3`), and their intersection `4/15 = 4/5 · 1/3`; the
  first coordinate law is `Ber(0, 1, 1/5)`, and changing the centroid to `(0, 0)` changes the law;
* the mixture with proportions `(1/4, 3/4)` of this law and of the law with centroid `(0, 0)` and
  dispersions `(1/10, 2/5)` gives `{(1, 1)}` the probability `29/300`, not the value `21/100` of
  swapped proportions; the joint law gives `(1, (1, 1))` the probability `3/100` and the second
  marginal `29/300`, and the sample `((1, 1), (1, 0))` has probability `29/300 · 107/600`.
* Direct computations from the definitions (through `Measure.pi_singleton`,
  `Measure.sum_apply_of_countable` and `Measure.prod_prod`, not through the module's theorems):
  the product formula and the law at `(1, 1)` are `4/5 · 1/3`, the mixture at `(1, 1)` is
  `29/300`, the sample above has probability `29/300 · 107/600`, and the joint law gives the
  component `1` the probability `3/4`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval

namespace MathlibExtTest.Probability.Distributions.CentroidBernoulli

/-- The dispersion `1/5`. -/
noncomputable abbrev e₁ : I := ⟨1 / 5, by norm_num, by norm_num⟩
/-- The dispersion `1/3`. -/
noncomputable abbrev e₂ : I := ⟨1 / 3, by norm_num, by norm_num⟩
/-- The dispersion `1/10`. -/
noncomputable abbrev e₃ : I := ⟨1 / 10, by norm_num, by norm_num⟩
/-- The dispersion `2/5`. -/
noncomputable abbrev e₄ : I := ⟨2 / 5, by norm_num, by norm_num⟩

/-- The centroid `(1, 0)`. -/
abbrev μ₀ : Fin 2 → Bool := ![true, false]
/-- The centroid `(0, 0)`. -/
abbrev μ₁ : Fin 2 → Bool := ![false, false]
/-- The dispersions `(1/5, 1/3)`. -/
noncomputable abbrev ε₀ : Fin 2 → I := ![e₁, e₂]
/-- The dispersions `(1/10, 2/5)`. -/
noncomputable abbrev ε₁ : Fin 2 → I := ![e₃, e₄]

theorem weight_μ₀_ε₀ (x : Fin 2 → Bool) :
    centroidBernoulliWeight μ₀ (fun j => (ε₀ j : ℝ)) x =
      (if x 0 = true then 4 / 5 else 1 / 5) * (if x 1 = false then 2 / 3 else 1 / 3) := by
  rw [centroidBernoulliWeight_eq_prod_ite, Fin.prod_univ_two]
  congr 1 <;> simp <;> split_ifs <;> norm_num

/-! ## The product formula -/

example : centroidBernoulliWeight μ₀ (fun j => (ε₀ j : ℝ)) ![true, false] = 8 / 15 := by
  rw [weight_μ₀_ε₀]; norm_num

example : centroidBernoulliWeight μ₀ (fun j => (ε₀ j : ℝ)) ![false, true] = 1 / 15 := by
  rw [weight_μ₀_ε₀]; norm_num

example : centroidBernoulliWeight μ₀ (fun j => (ε₀ j : ℝ)) ![true, true] = 4 / 15 := by
  rw [weight_μ₀_ε₀]; norm_num

-- A law that swapped `ε` and `1 - ε` would give `(1, 1)` the value `1/5 · 2/3 = 2/15`.
example : centroidBernoulliWeight μ₀ (fun j => (ε₀ j : ℝ)) ![true, true] ≠ 2 / 15 := by
  rw [weight_μ₀_ε₀]; norm_num

-- The definition itself, with the exponents `|x_j - μ_j|`: at `x = (0, 0)` only the first
-- coordinate differs from the centroid.
example : centroidBernoulliWeight μ₀ (fun j => (ε₀ j : ℝ)) ![false, false] = 1 / 5 * (2 / 3) := by
  simp [centroidBernoulliWeight, Fin.prod_univ_two]
  norm_num

-- The centroid is the most probable vector.
example : centroidBernoulliWeight μ₀ (fun j => (ε₀ j : ℝ)) μ₀ = 8 / 15 := by
  rw [weight_μ₀_ε₀]; norm_num

/-! ## The law -/

example : (centroidBernoulli μ₀ ε₀).real {![true, true]} = 4 / 15 := by
  rw [centroidBernoulli_real_singleton, weight_μ₀_ε₀]; norm_num

example : (centroidBernoulli μ₀ ε₀).real {x | x 0 = true} = 4 / 5 := by
  rw [centroidBernoulli_real_eval_eq_true]; norm_num

example : (centroidBernoulli μ₀ ε₀).real {x | x 1 = true} = 1 / 3 := by
  rw [centroidBernoulli_real_eval_eq_true]; norm_num

example : (centroidBernoulli μ₀ ε₀).real {x | x 1 = true} ≠ 2 / 3 := by
  rw [centroidBernoulli_real_eval_eq_true]; norm_num

-- The joint event `x 0 = 1, x 1 = 1` has the product probability `4/5 · 1/3`.
example : (centroidBernoulli μ₀ ε₀).real {x | x 0 = true ∧ x 1 = true} = 4 / 5 * (1 / 3) := by
  have h : {x : Fin 2 → Bool | x 0 = true ∧ x 1 = true} = {![true, true]} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h0, h1⟩
      funext j
      fin_cases j <;> simp [h0, h1]
    · rintro rfl
      simp
  rw [h, centroidBernoulli_real_singleton, weight_μ₀_ε₀]
  norm_num

example : (centroidBernoulli μ₀ ε₀).map (Function.eval 0) = bernoulliMeasure false true e₁ := by
  rw [map_eval_centroidBernoulli]
  rfl

example : iIndepFun (fun j (x : Fin 2 → Bool) => x j) (centroidBernoulli μ₀ ε₀) :=
  iIndepFun_centroidBernoulli μ₀ ε₀

-- Changing the centroid changes the law: under the centroid `(0, 0)` the vector `(1, 1)` has
-- probability `1/5 · 1/3`.
example : centroidBernoulli μ₀ ε₀ ≠ centroidBernoulli μ₁ ε₀ := by
  intro h
  have h1 := congrArg (fun m : Measure (Fin 2 → Bool) => m.real {![true, true]}) h
  simp only [centroidBernoulli_real_singleton, centroidBernoulliWeight_eq_prod_ite,
    Fin.prod_univ_two] at h1
  norm_num at h1

/-! ## Mixtures -/

/-- The mixing proportions `(1/4, 3/4)`. -/
noncomputable def w₂ : Fin 2 → ℝ := ![1 / 4, 3 / 4]

theorem w₂_nonneg (k : Fin 2) : 0 ≤ w₂ k := by
  fin_cases k <;> norm_num [w₂]

/-- The probability mass function with values `(1/4, 3/4)`. -/
noncomputable def π₂ : PMF (Fin 2) :=
  PMF.ofFintype (fun k => ENNReal.ofReal (w₂ k)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => w₂_nonneg k]
    norm_num [w₂, Fin.sum_univ_two])

theorem π₂_toReal (k : Fin 2) : (π₂ k).toReal = w₂ k := by
  rw [π₂, PMF.ofFintype_apply, ENNReal.toReal_ofReal (w₂_nonneg k)]

/-- The centroids `(1, 0)` and `(0, 0)`. -/
abbrev μs : Fin 2 → Fin 2 → Bool := ![μ₀, μ₁]
/-- The dispersions `(1/5, 1/3)` and `(1/10, 2/5)`. -/
noncomputable abbrev εs : Fin 2 → Fin 2 → I := ![ε₀, ε₁]

theorem weight_μ₁_ε₁ (x : Fin 2 → Bool) :
    centroidBernoulliWeight μ₁ (fun j => (ε₁ j : ℝ)) x =
      (if x 0 = false then 9 / 10 else 1 / 10) * (if x 1 = false then 3 / 5 else 2 / 5) := by
  rw [centroidBernoulliWeight_eq_prod_ite, Fin.prod_univ_two]
  congr 1 <;> simp <;> split_ifs <;> norm_num

theorem mixture_real_singleton (x : Fin 2 → Bool) :
    (centroidBernoulliMixture π₂ μs εs).real {x} =
      1 / 4 * ((if x 0 = true then 4 / 5 else 1 / 5) * (if x 1 = false then 2 / 3 else 1 / 3)) +
        3 / 4 * ((if x 0 = false then 9 / 10 else 1 / 10) *
          (if x 1 = false then 3 / 5 else 2 / 5)) := by
  rw [centroidBernoulliMixture_real_singleton, Fin.sum_univ_two, π₂_toReal, π₂_toReal]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [weight_μ₀_ε₀, weight_μ₁_ε₁]
  norm_num [w₂]

example : (centroidBernoulliMixture π₂ μs εs).real {![true, true]} = 29 / 300 := by
  rw [mixture_real_singleton]; norm_num

-- Swapped proportions would give `3/4 · 4/15 + 1/4 · 1/25 = 21/100`.
example : (centroidBernoulliMixture π₂ μs εs).real {![true, true]} ≠ 21 / 100 := by
  rw [mixture_real_singleton]; norm_num

example : (centroidBernoulliMixture π₂ μs εs).real {![true, false]} = 107 / 600 := by
  rw [mixture_real_singleton]; norm_num

example : (centroidBernoulliMixtureJoint π₂ μs εs).real ({1} ×ˢ {![true, true]}) = 3 / 100 := by
  rw [centroidBernoulliMixtureJoint_real_singleton, π₂_toReal]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [weight_μ₁_ε₁]
  norm_num [w₂]

example : (centroidBernoulliMixtureJoint π₂ μs εs).real ({0} ×ˢ {![true, true]}) ≠ 3 / 100 := by
  rw [centroidBernoulliMixtureJoint_real_singleton, π₂_toReal]
  simp only [Matrix.cons_val_zero]
  rw [weight_μ₀_ε₀]
  norm_num [w₂]

example :
    (centroidBernoulliMixtureJoint π₂ μs εs).real (Set.univ ×ˢ {![true, true]}) = 29 / 300 := by
  rw [centroidBernoulliMixtureJoint_real_univ_prod, mixture_real_singleton]; norm_num

example :
    (centroidBernoulliMixtureSample 2 π₂ μs εs).real {![![true, true], ![true, false]]} =
      29 / 300 * (107 / 600) := by
  rw [centroidBernoulliMixtureSample_real_singleton, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← centroidBernoulliMixture_real_singleton, ← centroidBernoulliMixture_real_singleton,
    mixture_real_singleton, mixture_real_singleton]
  norm_num

/-! ## Direct computations from the definitions -/

theorem ber_real (m b : Bool) (p : I) :
    (bernoulliMeasure (!m) m p).real {b} = if b = m then 1 - (p : ℝ) else p := by
  rw [bernoulliMeasure_real_apply p (measurableSet_singleton b)]
  cases m <;> cases b <;> simp [coe_symm_eq]

theorem cb_real (μ : Fin 2 → Bool) (ε : Fin 2 → I) (x : Fin 2 → Bool) :
    (centroidBernoulli μ ε).real {x} =
      (bernoulliMeasure (!μ 0) (μ 0) (ε 0)).real {x 0} *
        (bernoulliMeasure (!μ 1) (μ 1) (ε 1)).real {x 1} := by
  rw [measureReal_def, centroidBernoulli, Measure.pi_singleton, ENNReal.toReal_prod,
    Fin.prod_univ_two]
  rfl

theorem mixture_real_direct (x : Fin 2 → Bool) :
    (centroidBernoulliMixture π₂ μs εs).real {x} =
      w₂ 0 * (centroidBernoulli (μs 0) (εs 0)).real {x} +
        w₂ 1 * (centroidBernoulli (μs 1) (εs 1)).real {x} := by
  rw [measureReal_def, centroidBernoulliMixture, Measure.sum_apply_of_countable, tsum_fintype,
    Fin.sum_univ_two, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (measure_ne_top _ _))
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, π₂_toReal, π₂_toReal, ← measureReal_def,
    ← measureReal_def]

example : centroidBernoulliWeight μ₀ (fun j => (ε₀ j : ℝ)) ![true, true] = 4 / 5 * (1 / 3) := by
  simp [centroidBernoulliWeight, Fin.prod_univ_two]
  norm_num

example : (centroidBernoulli μ₀ ε₀).real {![true, true]} = 4 / 5 * (1 / 3) := by
  rw [cb_real, ber_real, ber_real]
  norm_num

example : (centroidBernoulliMixture π₂ μs εs).real {![true, true]} = 29 / 300 := by
  rw [mixture_real_direct, cb_real, cb_real]
  simp only [ber_real]
  norm_num [w₂]

example :
    (centroidBernoulliMixtureSample 2 π₂ μs εs).real {![![true, true], ![true, false]]} =
      29 / 300 * (107 / 600) := by
  rw [measureReal_def, centroidBernoulliMixtureSample, Measure.pi_singleton, ENNReal.toReal_prod,
    Fin.prod_univ_two, ← measureReal_def, ← measureReal_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mixture_real_direct, mixture_real_direct, cb_real, cb_real, cb_real, cb_real]
  simp only [ber_real]
  norm_num [w₂]

example : (centroidBernoulliMixtureJoint π₂ μs εs).real ({1} ×ˢ Set.univ) = 3 / 4 := by
  rw [measureReal_def, centroidBernoulliMixtureJoint, Measure.sum_apply_of_countable,
    tsum_fintype, Fin.sum_univ_two, smul_apply, smul_apply, Measure.prod_prod, Measure.prod_prod,
    measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, Measure.dirac_apply,
    Measure.dirac_apply]
  simp only [Set.mem_singleton_iff, zero_ne_one, not_false_eq_true, Set.indicator_of_notMem,
    Set.indicator_of_mem, Pi.one_apply, mul_one, mul_zero, zero_add]
  rw [π₂_toReal]
  norm_num [w₂]

end MathlibExtTest.Probability.Distributions.CentroidBernoulli
