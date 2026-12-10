/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.DirichletMultinomial
import Mathlib.Tactic

/-!
# Prestige-biased choice of role-models

In the cultural-transmission model of Egozi and Ram (2024), the copiers of a generation choose
role-models one at a time. With a success-bias weight `0 < α < 1`, a positive success-bias
function `β`, trait values `Aⱼ` of the role-models and an estimation error `e` common to all
copiers, a copier who comes after `n` others chooses role-model `j` with probability
`(α β(Aⱼ + e) + (1 - α) Kⱼ) / (α ∑ₖ β(Aₖ + e) + (1 - α) n)`, where `Kⱼ` is the number of earlier
copiers of `j` (prestige). Dividing by `1 - α` shows that this is a Pólya urn in which role-model
`j` starts with weight `θⱼ = α / (1 - α) β(Aⱼ + e)`, so that the numbers of copiers follow the
Dirichlet–multinomial law with parameter `θ`.

## Main definitions

* `choiceProb`: the probability `G_{i,j}` that the next copier chooses role-model `j`.
* `choiceLaw`: the measure on the sequences of choices of `n` copiers, built one choice at a time;
  for `0 < α < 1` and `β > 0` it is the law of the choice process.
* `urnWeight`: the initial urn weights `θⱼ`.

## Main results

* `choiceLaw_eq_blackwellMacQueen`: the choice process is the Blackwell–MacQueen urn, that is a
  Pólya urn with initial weights `θ`.
* `choiceLaw_counts_dirichletMultinomial`: the expected numbers of copiers, the
  Dirichlet–multinomial law of the copier counts with its mean and variance, the limit `α → 1`
  (independent choices) and the limits as `α → 0` (overdispersion, a single role-model copied by
  all).

## Implementation notes

The `N = m + 1` role-models are indexed by `Fin (m + 1)`, and the choices of `n` copiers form a
sequence `s : Fin n → Fin (m + 1)`, whose count `#{i | s i = j}` is the source's `K_{n,j}`. The
definitions accept every real `α` and every function `β`; the results assume `0 < α < 1` and
`β > 0`. As in the source, the theorem `choiceLaw_counts_dirichletMultinomial` has as many copiers
as role-models; `choiceLaw_eq_blackwellMacQueen` holds for every number of copiers.

## References

* S. Egozi and Y. Ram, *Prestige bias in cultural evolutionary dynamics*, R. Soc. Open Sci. 11
  (2024) 230650.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace Domains.Biology.PopulationGenetics.PrestigeBias

variable {m : ℕ}

/-- **Influence of a role-model under success and prestige bias.** Let there be $m + 1$
role-models with trait values $A_0, \dots, A_m$, let `β` be a success-bias function, `e` an
estimation error and `α` a success-bias weight. After earlier copiers made the choices
`xs : Fin n → Fin (m + 1)`, role-model `j` has influence
$G = (\alpha \beta(A_j + e) + (1 - \alpha) K_j) / (\alpha \sum_k \beta(A_k + e) + (1 - \alpha) n)$,
where $K_j$ = `#{i | xs i = j}` is its number of earlier copiers.

Source: introduced here, for the influence $G_{i,j}$ of S. Egozi and Y. Ram, *Prestige bias in
cultural evolutionary dynamics*, R. Soc. Open Sci. 11 (2024) 230650, equations (2.8)–(2.10), which
is stated there for the success-bias function `β` of equation (2.5), for weights $\alpha_{i,j}$,
which may depend on the copier and the role-model, and for estimation errors $e_i$, which may
depend on the copier, with the normalizing factor $W_i$ of equation (2.10) as denominator. -/
noncomputable def choiceProb (α : ℝ) (β : ℝ → ℝ) (A : Fin (m + 1) → ℝ) (e : ℝ) {n : ℕ}
    (xs : Fin n → Fin (m + 1)) (j : Fin (m + 1)) : ℝ :=
  (α * β (A j + e) + (1 - α) * #{i | xs i = j}) / (α * ∑ k, β (A k + e) + (1 - α) * n)

/-- **Measure of prestige-biased role-model choices.** For a success-bias weight `α`, a
success-bias function `β`, trait values `A` of $m + 1$ role-models and an estimation error `e`,
the measure on the choices `s : Fin n → Fin (m + 1)` of `n` copiers built one choice at a time:
given the choices `xs` of the first `i` copiers, copier $i + 1$ chooses role-model `j` with weight
`max (choiceProb α β A e xs j) 0`.

Source: introduced here, for the role-model choice process of S. Egozi and Y. Ram, *Prestige bias
in cultural evolutionary dynamics*, R. Soc. Open Sci. 11 (2024) 230650, equations (2.7)–(2.10),
which is stated there for the success-bias function `β` of equation (2.5), for weights
$\alpha_{i,j}$, which may depend on the copier and the role-model, and for estimation errors $e_i$,
which may depend on the copier. -/
noncomputable def choiceLaw (α : ℝ) (β : ℝ → ℝ) (A : Fin (m + 1) → ℝ) (e : ℝ) :
    (n : ℕ) → Measure (Fin n → Fin (m + 1))
  | 0 => Measure.dirac fun i ↦ i.elim0
  | n + 1 => (choiceLaw α β A e n).bind fun xs ↦
      (∑ j, ENNReal.ofReal (choiceProb α β A e xs j) • Measure.dirac j).map
        fun x ↦ Fin.snoc (α := fun _ ↦ Fin (m + 1)) xs x

/-- **Initial urn weights of prestige-biased choice.** For a success-bias weight `α`, a
success-bias function `β`, trait values `A` and an estimation error `e`, the weight
$\theta_j = \alpha / (1 - \alpha) \cdot \beta(A_j + e)$ of role-model `j`, with $x / 0$ read as $0$.

Source: introduced here, for the initial weight $o_j = \alpha' \beta(A'_j)$ of S. Egozi and Y. Ram,
*Prestige bias in cultural evolutionary dynamics*, R. Soc. Open Sci. 11 (2024) 230650, proof of
Result 3.2, which is stated there with $\alpha' = \alpha / (1 - \alpha)$ and $A'_j = A_j + e$
for the success-bias weight `α` of equation (2.10) and the success-bias function `β` of
equation (2.5). -/
noncomputable def urnWeight (α : ℝ) (β : ℝ → ℝ) (A : Fin (m + 1) → ℝ) (e : ℝ)
    (j : Fin (m + 1)) : ℝ :=
  α / (1 - α) * β (A j + e)

section Bridge

variable {α : ℝ} {β : ℝ → ℝ} {A : Fin (m + 1) → ℝ} {e : ℝ}

private theorem sum_weight_pos (hβ : ∀ x, 0 < β x) : 0 < ∑ k, β (A k + e) :=
  Finset.sum_pos (fun _ _ ↦ hβ _) univ_nonempty

private theorem sum_smul_dirac_singleton (c : Fin (m + 1) → ℝ≥0∞) (i : Fin (m + 1)) :
    (∑ j, c j • Measure.dirac j : Measure (Fin (m + 1))) {i} = c i := by
  simp [Measure.dirac_apply', Set.indicator_apply]

private theorem isProbabilityMeasure_base (hβ : ∀ x, 0 < β x) :
    IsProbabilityMeasure
      (∑ j, ENNReal.ofReal (β (A j + e) / ∑ k, β (A k + e)) • Measure.dirac j :
        Measure (Fin (m + 1))) := by
  constructor
  have hW := sum_weight_pos (A := A) (e := e) hβ
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, measure_univ, smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ (div_pos (hβ _) hW).le, ← Finset.sum_div,
    div_self hW.ne', ENNReal.ofReal_one]

private theorem base_singleton (β : ℝ → ℝ) (A : Fin (m + 1) → ℝ) (e : ℝ) (j : Fin (m + 1)) :
    (∑ i, ENNReal.ofReal (β (A i + e) / ∑ k, β (A k + e)) • Measure.dirac i :
        Measure (Fin (m + 1))) {j} = ENNReal.ofReal (β (A j + e) / ∑ k, β (A k + e)) :=
  sum_smul_dirac_singleton _ j

private theorem base_real_singleton (hβ : ∀ x, 0 < β x) (j : Fin (m + 1)) :
    (∑ i, ENNReal.ofReal (β (A i + e) / ∑ k, β (A k + e)) • Measure.dirac i :
        Measure (Fin (m + 1))).real {j} = β (A j + e) / ∑ k, β (A k + e) := by
  rw [measureReal_def, base_singleton,
    ENNReal.toReal_ofReal (div_pos (hβ _) (sum_weight_pos hβ)).le]

-- One step of the choice process is one draw from the Pólya urn.
private theorem choiceStep_eq (hα₀ : 0 < α) (hα₁ : α < 1) (hβ : ∀ x, 0 < β x) {n : ℕ}
    (xs : Fin n → Fin (m + 1)) :
    (∑ j, ENNReal.ofReal (choiceProb α β A e xs j) • Measure.dirac j : Measure (Fin (m + 1))) =
      polyaUrnPredictive (α / (1 - α) * ∑ k, β (A k + e))
        (∑ j, ENNReal.ofReal (β (A j + e) / ∑ k, β (A k + e)) • Measure.dirac j) xs := by
  have hW := sum_weight_pos (A := A) (e := e) hβ
  have h1 : 0 < 1 - α := by linarith
  have hθ : 0 < α / (1 - α) * ∑ k, β (A k + e) := mul_pos (div_pos hα₀ h1) hW
  refine Measure.ext_of_singleton fun i ↦ ?_
  rw [sum_smul_dirac_singleton, polyaUrnPredictive_apply _ _ xs (measurableSet_singleton i),
    base_singleton]
  simp only [Set.mem_singleton_iff]
  rw [← ENNReal.ofReal_mul hθ.le, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_add (mul_nonneg hθ.le (div_pos (hβ _) hW).le) (Nat.cast_nonneg _),
    ← ENNReal.ofReal_div_of_pos (add_pos_of_pos_of_nonneg hθ (Nat.cast_nonneg _))]
  congr 1
  rw [choiceProb]
  have hβi := hβ (A i + e)
  field_simp

/-- **Prestige-biased role-model choice is a Pólya urn.** Let `0 < α < 1`, let `β` be positive,
and let `A` be trait values of `m + 1` role-models and `e` an estimation error. The law of the
choices of `n` copiers is the law of the first `n` draws of the Blackwell–MacQueen urn with
parameter `α / (1 - α) ∑ₖ β(Aₖ + e)` and base measure giving role-model `j` probability
`β(Aⱼ + e) / ∑ₖ β(Aₖ + e)`, that is, of the Pólya urn in which role-model `j` starts with weight
`α / (1 - α) β(Aⱼ + e)` and gains one unit of weight each time it is chosen.

Source: S. Egozi and Y. Ram, *Prestige bias in cultural evolutionary dynamics*, R. Soc. Open Sci.
11 (2024) 230650, Result 3.2, which states it for the success-bias function `β` of equation (2.5)
and as many copiers as role-models; for every positive `β` and every number of copiers it is
derived here. -/
theorem choiceLaw_eq_blackwellMacQueen (hα₀ : 0 < α) (hα₁ : α < 1) (hβ : ∀ x, 0 < β x)
    (n : ℕ) :
    choiceLaw α β A e n = blackwellMacQueen (α / (1 - α) * ∑ k, β (A k + e))
      (∑ j, ENNReal.ofReal (β (A j + e) / ∑ k, β (A k + e)) • Measure.dirac j) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [choiceLaw, blackwellMacQueen, ih]
    congr 1
    funext xs
    rw [choiceStep_eq hα₀ hα₁ hβ xs]

end Bridge

section Counts

variable {α : ℝ} {β : ℝ → ℝ} {A : Fin (m + 1) → ℝ} {e : ℝ}

private theorem urnWeight_pos (hα₀ : 0 < α) (hα₁ : α < 1) (hβ : ∀ x, 0 < β x)
    (j : Fin (m + 1)) : 0 < urnWeight α β A e j :=
  mul_pos (div_pos hα₀ (by linarith)) (hβ _)

private theorem sum_urnWeight (α : ℝ) (β : ℝ → ℝ) (A : Fin (m + 1) → ℝ) (e : ℝ) :
    ∑ k, urnWeight α β A e k = α / (1 - α) * ∑ k, β (A k + e) := by
  simp only [urnWeight, Finset.mul_sum]

private theorem urnWeight_div_sum (hα₀ : 0 < α) (hα₁ : α < 1) (j : Fin (m + 1)) :
    urnWeight α β A e j / ∑ k, urnWeight α β A e k = β (A j + e) / ∑ k, β (A k + e) := by
  have hc : 0 < α / (1 - α) := div_pos hα₀ (by linarith)
  rw [sum_urnWeight, urnWeight, mul_div_mul_left _ _ hc.ne']

-- The Dirichlet parameters of the urn are the initial weights.
private theorem urn_params_eq (hα₀ : 0 < α) (hα₁ : α < 1) (hβ : ∀ x, 0 < β x) :
    (fun i ↦ (α / (1 - α) * ∑ k, β (A k + e)) *
      (∑ j, ENNReal.ofReal (β (A j + e) / ∑ k, β (A k + e)) • Measure.dirac j :
        Measure (Fin (m + 1))).real {i}) = urnWeight α β A e := by
  funext i
  rw [base_real_singleton hβ, urnWeight]
  have hW := sum_weight_pos (A := A) (e := e) hβ
  field_simp

private theorem base_pos (hβ : ∀ x, 0 < β x) (i : Fin (m + 1)) :
    0 < (∑ j, ENNReal.ofReal (β (A j + e) / ∑ k, β (A k + e)) • Measure.dirac j :
        Measure (Fin (m + 1))) {i} := by
  rw [base_singleton]
  exact ENNReal.ofReal_pos.2 (div_pos (hβ _) (sum_weight_pos hβ))

private theorem urn_param_pos (hα₀ : 0 < α) (hα₁ : α < 1) (hβ : ∀ x, 0 < β x) :
    0 < α / (1 - α) * ∑ k, β (A k + e) :=
  mul_pos (div_pos hα₀ (by linarith)) (sum_weight_pos hβ)

private theorem map_counts_choiceLaw (hα₀ : 0 < α) (hα₁ : α < 1) (hβ : ∀ x, 0 < β x) (n : ℕ)
    (k : Fin (m + 1) → ℕ) :
    (choiceLaw α β A e n).map (fun s j ↦ #{i | s i = j}) {k} =
      ENNReal.ofReal (dirichletMultinomialReal n (urnWeight α β A e) k) := by
  have := isProbabilityMeasure_base (A := A) (e := e) hβ
  rw [choiceLaw_eq_blackwellMacQueen hα₀ hα₁ hβ,
    map_counts_blackwellMacQueen (urn_param_pos hα₀ hα₁ hβ) (base_pos hβ),
    urn_params_eq hα₀ hα₁ hβ]

private theorem choiceLaw_singleton (hα₀ : 0 < α) (hα₁ : α < 1) (hβ : ∀ x, 0 < β x) {n : ℕ}
    (s : Fin n → Fin (m + 1)) :
    choiceLaw α β A e n {s} =
      ENNReal.ofReal (dirichletMarginal (urnWeight α β A e) fun j ↦ #{i | s i = j}) := by
  have := isProbabilityMeasure_base (A := A) (e := e) hβ
  rw [choiceLaw_eq_blackwellMacQueen hα₀ hα₁ hβ,
    blackwellMacQueen_singleton (urn_param_pos hα₀ hα₁ hβ) (base_pos hβ),
    urn_params_eq hα₀ hα₁ hβ]

private theorem integral_counts_choiceLaw (hα₀ : 0 < α) (hα₁ : α < 1) (hβ : ∀ x, 0 < β x)
    (n : ℕ) (j : Fin (m + 1)) :
    ∫ s, (#{i | s i = j} : ℝ) ∂choiceLaw α β A e n =
      n * (urnWeight α β A e j / ∑ k, urnWeight α β A e k) := by
  have := isProbabilityMeasure_base (A := A) (e := e) hβ
  rw [choiceLaw_eq_blackwellMacQueen hα₀ hα₁ hβ,
    integral_counts_blackwellMacQueen (urn_param_pos hα₀ hα₁ hβ) (base_pos hβ),
    base_real_singleton hβ, urnWeight_div_sum hα₀ hα₁]

private theorem variance_counts_choiceLaw (hα₀ : 0 < α) (hα₁ : α < 1) (hβ : ∀ x, 0 < β x)
    (n : ℕ) (j : Fin (m + 1)) :
    variance (fun s ↦ (#{i | s i = j} : ℝ)) (choiceLaw α β A e n) =
      n * (urnWeight α β A e j / ∑ k, urnWeight α β A e k) *
        (1 - urnWeight α β A e j / ∑ k, urnWeight α β A e k) *
        ((n + ∑ k, urnWeight α β A e k) / (1 + ∑ k, urnWeight α β A e k)) := by
  have := isProbabilityMeasure_base (A := A) (e := e) hβ
  rw [choiceLaw_eq_blackwellMacQueen hα₀ hα₁ hβ,
    variance_counts_blackwellMacQueen (urn_param_pos hα₀ hα₁ hβ) (base_pos hβ),
    base_real_singleton hβ, urnWeight_div_sum hα₀ hα₁, sum_urnWeight]

-- The rising factorial at a multiple of `α / (1 - α)`, cleared of denominators.
private theorem ascPochhammer_eval_div_mul (hα : α ≠ 1) (k : ℕ) (y : ℝ) :
    (ascPochhammer ℝ k).eval (α / (1 - α) * y) =
      (∏ r ∈ range k, (α * y + (1 - α) * r)) / (1 - α) ^ k := by
  have h1 : 1 - α ≠ 0 := sub_ne_zero.2 (Ne.symm hα)
  rw [eq_div_iff (pow_ne_zero _ h1)]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, prod_range_succ, ← ih, pow_succ]
    field_simp

-- The Dirichlet–multinomial mass at the initial weights, as a rational function of `α`.
private theorem dirichletMultinomialReal_urnWeight (hα₀ : 0 < α) (hα₁ : α < 1)
    (hβ : ∀ x, 0 < β x) {n : ℕ} {k : Fin (m + 1) → ℕ} (hk : ∑ j, k j = n) :
    dirichletMultinomialReal n (urnWeight α β A e) k =
      Nat.multinomial univ k * (∏ j, ∏ r ∈ range (k j), (α * β (A j + e) + (1 - α) * r)) /
        ∏ r ∈ range n, (α * ∑ l, β (A l + e) + (1 - α) * r) := by
  have h1 : 1 - α ≠ 0 := by linarith
  have hW := sum_weight_pos (A := A) (e := e) hβ
  have hD : ∏ r ∈ range n, (α * ∑ l, β (A l + e) + (1 - α) * r) ≠ 0 :=
    (Finset.prod_pos fun r _ ↦ add_pos_of_pos_of_nonneg (mul_pos hα₀ hW)
      (mul_nonneg (by linarith) (Nat.cast_nonneg _))).ne'
  rw [dirichletMultinomialReal, ite_eq_left hk,
    dirichletMarginal_eq_prod_ascPochhammer (urnWeight_pos hα₀ hα₁ hβ), sum_urnWeight, hk]
  simp only [urnWeight, ascPochhammer_eval_div_mul hα₁.ne]
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hk]
  field_simp

private theorem tendsto_dirichletMultinomialReal_one (hβ : ∀ x, 0 < β x) (n : ℕ)
    (k : Fin (m + 1) → ℕ) :
    Tendsto (fun α ↦ dirichletMultinomialReal n (urnWeight α β A e) k) (𝓝[<] 1)
      (𝓝 (multinomialReal n (fun j ↦ β (A j + e) / ∑ l, β (A l + e)) k)) := by
  by_cases hk : ∑ j, k j = n
  · have hW := sum_weight_pos (A := A) (e := e) hβ
    set F : ℝ → ℝ := fun α ↦
      Nat.multinomial univ k * (∏ j, ∏ r ∈ range (k j), (α * β (A j + e) + (1 - α) * r)) /
        ∏ r ∈ range n, (α * ∑ l, β (A l + e) + (1 - α) * r) with hF
    have hF1 : F 1 = multinomialReal n (fun j ↦ β (A j + e) / ∑ l, β (A l + e)) k := by
      simp only [hF, one_mul, sub_self, zero_mul, add_zero, prod_const, card_range]
      rw [multinomialReal, ite_eq_left hk]
      simp only [div_pow]
      rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hk, mul_div_assoc]
    have hcont : ContinuousAt F 1 := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      simp only [one_mul, sub_self, zero_mul, add_zero, prod_const, card_range]
      exact pow_ne_zero _ hW.ne'
    rw [← hF1]
    refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with α hα
    exact (dirichletMultinomialReal_urnWeight hα.1 hα.2 hβ hk).symm
  · simp only [dirichletMultinomialReal_of_sum_ne hk, multinomialReal_of_sum_ne hk]
    exact tendsto_const_nhds

private theorem counts_const (j : Fin (m + 1)) :
    (fun i ↦ #{k : Fin (m + 1) | (fun _ ↦ j : Fin (m + 1) → Fin (m + 1)) k = i}) =
      fun i ↦ if j = i then m + 1 else 0 := by
  funext i
  by_cases h : j = i <;> simp [h]

-- All copiers choose role-model `j`: a rational function of `α / (1 - α)`.
private theorem choiceLaw_const_toReal (hα₀ : 0 < α) (hα₁ : α < 1) (hβ : ∀ x, 0 < β x)
    (j : Fin (m + 1)) :
    (choiceLaw α β A e (m + 1) {fun _ ↦ j}).toReal =
      β (A j + e) / (∑ l, β (A l + e)) *
        ((ascPochhammer ℝ m).eval (α / (1 - α) * β (A j + e) + 1) /
          (ascPochhammer ℝ m).eval (α / (1 - α) * ∑ l, β (A l + e) + 1)) := by
  have hW := sum_weight_pos (A := A) (e := e) hβ
  have hc : 0 < α / (1 - α) := div_pos hα₀ (by linarith)
  rw [choiceLaw_singleton hα₀ hα₁ hβ, ENNReal.toReal_ofReal (dirichletMarginal_pos
    (urnWeight_pos hα₀ hα₁ hβ) _).le, counts_const,
    dirichletMarginal_eq_prod_ascPochhammer (urnWeight_pos hα₀ hα₁ hβ), sum_urnWeight]
  rw [Finset.prod_eq_single j (fun i _ hi ↦ by simp [Ne.symm hi]) (by simp)]
  simp only [ite_true, Finset.sum_ite_eq, Finset.mem_univ, ascPochhammer_succ_left,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_one, urnWeight]
  have hp1 : 0 < (ascPochhammer ℝ m).eval (α / (1 - α) * ∑ l, β (A l + e) + 1) :=
    ascPochhammer_pos _ _ (by positivity)
  have hβj := hβ (A j + e)
  field_simp

private theorem tendsto_choiceLaw_const (hβ : ∀ x, 0 < β x) (j : Fin (m + 1)) :
    Tendsto (fun α ↦ (choiceLaw α β A e (m + 1) {fun _ ↦ j}).toReal) (𝓝[>] 0)
      (𝓝 (β (A j + e) / ∑ l, β (A l + e))) := by
  set F : ℝ → ℝ := fun α ↦ β (A j + e) / (∑ l, β (A l + e)) *
    ((ascPochhammer ℝ m).eval (α / (1 - α) * β (A j + e) + 1) /
      (ascPochhammer ℝ m).eval (α / (1 - α) * ∑ l, β (A l + e) + 1)) with hF
  have hF0 : F 0 = β (A j + e) / ∑ l, β (A l + e) := by
    have h := ascPochhammer_pos m (1 : ℝ) one_pos
    simp only [hF, zero_div, zero_mul, zero_add]
    rw [div_self h.ne', mul_one]
  have hcont : ContinuousAt F 0 := by
    have hd : ContinuousAt (fun α : ℝ ↦ α / (1 - α)) 0 :=
      continuousAt_id.div (by fun_prop) (by norm_num)
    refine continuousAt_const.mul (ContinuousAt.div ?_ ?_ ?_)
    · exact (Polynomial.continuous _).continuousAt.comp ((hd.mul continuousAt_const).add
        continuousAt_const)
    · exact (Polynomial.continuous _).continuousAt.comp ((hd.mul continuousAt_const).add
        continuousAt_const)
    · simp only [zero_div, zero_mul, zero_add]
      exact (ascPochhammer_pos m (1 : ℝ) one_pos).ne'
  rw [← hF0]
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with α hα
  exact (choiceLaw_const_toReal hα.1 hα.2 hβ j).symm

private theorem tendsto_choiceLaw_exists_const (hβ : ∀ x, 0 < β x) :
    Tendsto (fun α ↦ (choiceLaw α β A e (m + 1) {s | ∃ j, ∀ i, s i = j}).toReal) (𝓝[>] 0)
      (𝓝 1) := by
  classical
  have hW := sum_weight_pos (A := A) (e := e) hβ
  have hset : {s : Fin (m + 1) → Fin (m + 1) | ∃ j, ∀ i, s i = j} =
      ↑(univ.image fun j : Fin (m + 1) ↦ (fun _ ↦ j : Fin (m + 1) → Fin (m + 1))) := by
    ext s
    simp only [Set.mem_ofPred_eq, coe_image, coe_univ, Set.image_univ, Set.mem_range]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, funext fun i ↦ (hj i).symm⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j, fun _ ↦ rfl⟩
  have hinj : Set.InjOn (fun j : Fin (m + 1) ↦ (fun _ ↦ j : Fin (m + 1) → Fin (m + 1)))
      (univ : Finset (Fin (m + 1))) := fun j _ j' _ h ↦ congrFun h 0
  have hlim : Tendsto (fun α ↦ ∑ j, (choiceLaw α β A e (m + 1) {fun _ ↦ j}).toReal) (𝓝[>] 0)
      (𝓝 (∑ j, β (A j + e) / ∑ l, β (A l + e))) :=
    tendsto_finsetSum _ fun j _ ↦ tendsto_choiceLaw_const hβ j
  rw [← Finset.sum_div, div_self hW.ne'] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with α hα
  have := isProbabilityMeasure_base (A := A) (e := e) hβ
  have : IsProbabilityMeasure (choiceLaw α β A e (m + 1)) := by
    rw [choiceLaw_eq_blackwellMacQueen hα.1 hα.2 hβ]
    exact isProbabilityMeasure_blackwellMacQueen (urn_param_pos hα.1 hα.2 hβ) _ _
  rw [hset, ← sum_measure_singleton, Finset.sum_image hinj,
    ENNReal.toReal_sum fun j _ ↦ measure_ne_top _ _]

private theorem antitoneOn_factor (hβ : ∀ x, 0 < β x) :
    AntitoneOn (fun α ↦ (((m + 1 : ℕ) : ℝ) + ∑ k, urnWeight α β A e k) /
      (1 + ∑ k, urnWeight α β A e k)) (Set.Ioo 0 1) := by
  intro a ha b hb hab
  have hW := sum_weight_pos (A := A) (e := e) hβ
  simp only [sum_urnWeight]
  have h1a : 0 < 1 - a := by linarith [ha.2]
  have h1b : 0 < 1 - b := by linarith [hb.2]
  have hθa : 0 ≤ a / (1 - a) * ∑ k, β (A k + e) := (mul_pos (div_pos ha.1 h1a) hW).le
  have hθ : a / (1 - a) * ∑ k, β (A k + e) ≤ b / (1 - b) * ∑ k, β (A k + e) := by
    refine mul_le_mul_of_nonneg_right ?_ hW.le
    rw [div_le_div_iff₀ h1a h1b]
    nlinarith
  have hN : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by norm_num
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.2 hN) (sub_nonneg.2 hθ)]

private theorem tendsto_factor :
    Tendsto (fun α ↦ (((m + 1 : ℕ) : ℝ) + ∑ k, urnWeight α β A e k) /
      (1 + ∑ k, urnWeight α β A e k)) (𝓝[>] 0) (𝓝 ((m + 1 : ℕ) : ℝ)) := by
  simp only [sum_urnWeight]
  have hd : ContinuousAt (fun α : ℝ ↦ α / (1 - α)) 0 :=
    continuousAt_id.div (by fun_prop) (by norm_num)
  have hc : ContinuousAt (fun α : ℝ ↦ (((m + 1 : ℕ) : ℝ) + α / (1 - α) * ∑ k, β (A k + e)) /
      (1 + α / (1 - α) * ∑ k, β (A k + e))) 0 :=
    (continuousAt_const.add (hd.mul continuousAt_const)).div
      (continuousAt_const.add (hd.mul continuousAt_const)) (by simp)
  have h0 : (((m + 1 : ℕ) : ℝ) + 0 / (1 - 0) * ∑ k, β (A k + e)) /
      (1 + 0 / (1 - 0) * ∑ k, β (A k + e)) = ((m + 1 : ℕ) : ℝ) := by simp
  have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rwa [h0] at h

end Counts

/-- **Dirichlet–multinomial law of prestige-biased role-model choice.** Let `N = m + 1`
role-models have trait values `A₀, …, A_m`, let `β` be a positive success-bias function and `e` an
estimation error common to all copiers, and let `N` copiers choose role-models one at a time with
the probabilities `choiceProb α β A e`, for a success-bias weight `0 < α < 1`. Write
`Kⱼ = #{i | sᵢ = j}` for the number of copiers of role-model `j`, `θⱼ = α / (1 - α) β(Aⱼ + e)`
(`urnWeight`) and `θ₀ = ∑ₖ θₖ`. Then:
* `E Kⱼ = N G_{1,j}`, where `G_{1,j} = β(Aⱼ + e) / ∑ₖ β(Aₖ + e)` is the probability that the
  first copier chooses `j`, and `N G_{1,j} = β(Aⱼ + e) / β̄` with `β̄ = (∑ₖ β(Aₖ + e)) / N`;
* the count vector `K` takes the value `k` with probability `dirichletMultinomialReal N θ k`, the
  Dirichlet–multinomial law with parameters `N` and `θ`, and this probability is the integral of
  the multinomial probability `multinomialReal N p k` against the Dirichlet law `Dir(θ)` of `p`;
* `E Kⱼ = N θⱼ / θ₀` and `Var Kⱼ = N (θⱼ / θ₀) (1 - θⱼ / θ₀) (N + θ₀) / (1 + θ₀)`;
* as `α → 1⁻`, the probability that `K = k` tends to the multinomial probability
  `multinomialReal N p k` of `N` independent choices with probabilities
  `pⱼ = β(Aⱼ + e) / ∑ₖ β(Aₖ + e)`;
* the overdispersion factor `(N + θ₀) / (1 + θ₀)` is antitone in `α` on `(0, 1)` and tends to `N`
  as `α → 0⁺`;
* as `α → 0⁺`, the probability that all copiers choose role-model `j` tends to
  `β(Aⱼ + e) / ∑ₖ β(Aₖ + e)`, and the probability that all copiers choose one and the same
  role-model tends to `1`.

Source: S. Egozi and Y. Ram, *Prestige bias in cultural evolutionary dynamics*, R. Soc. Open Sci.
11 (2024) 230650, Corollary 3.1 and equation (3.2) for the first item, which they state for the
success-bias function `β` of equation (2.5) (for every positive `β` it is derived here); the other
items are derived here from Result 3.2 there (`choiceLaw_eq_blackwellMacQueen`). Corollary 3.2
there gives, as an approximation, the Dirichlet-multinomial law with parameter `G₁`, the first
copier's choice probabilities, which sum to `1`; it is not the exact law, with parameter `θ`, when
`N ≥ 2` and `θ₀ ≠ 1`. -/
theorem choiceLaw_counts_dirichletMultinomial {β : ℝ → ℝ} (hβ : ∀ x, 0 < β x)
    (A : Fin (m + 1) → ℝ) (e : ℝ) :
    (∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ j,
      ∫ s, (#{i | s i = j} : ℝ) ∂choiceLaw α β A e (m + 1) =
          (m + 1 : ℕ) * choiceProb α β A e (fun i : Fin 0 ↦ i.elim0) j ∧
        choiceProb α β A e (fun i : Fin 0 ↦ i.elim0) j = β (A j + e) / ∑ k, β (A k + e) ∧
        (m + 1 : ℕ) * (β (A j + e) / ∑ k, β (A k + e)) =
          β (A j + e) / ((∑ k, β (A k + e)) / (m + 1 : ℕ))) ∧
    (∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ k : Fin (m + 1) → ℕ,
      (choiceLaw α β A e (m + 1)).map (fun s j ↦ #{i | s i = j}) {k} =
          ENNReal.ofReal (dirichletMultinomialReal (m + 1) (urnWeight α β A e) k) ∧
        ENNReal.ofReal (dirichletMultinomialReal (m + 1) (urnWeight α β A e) k) =
          ∫⁻ p, ENNReal.ofReal (multinomialReal (m + 1) p k)
            ∂dirichletMeasure (urnWeight α β A e)) ∧
    (∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ j,
      ∫ s, (#{i | s i = j} : ℝ) ∂choiceLaw α β A e (m + 1) =
          (m + 1 : ℕ) * (urnWeight α β A e j / ∑ k, urnWeight α β A e k) ∧
        variance (fun s ↦ (#{i | s i = j} : ℝ)) (choiceLaw α β A e (m + 1)) =
          (m + 1 : ℕ) * (urnWeight α β A e j / ∑ k, urnWeight α β A e k) *
            (1 - urnWeight α β A e j / ∑ k, urnWeight α β A e k) *
            (((m + 1 : ℕ) + ∑ k, urnWeight α β A e k) / (1 + ∑ k, urnWeight α β A e k))) ∧
    (∀ k : Fin (m + 1) → ℕ,
      Tendsto (fun α ↦ ((choiceLaw α β A e (m + 1)).map (fun s j ↦ #{i | s i = j}) {k}).toReal)
        (𝓝[<] 1) (𝓝 (multinomialReal (m + 1) (fun j ↦ β (A j + e) / ∑ l, β (A l + e)) k))) ∧
    AntitoneOn (fun α ↦ (((m + 1 : ℕ) : ℝ) + ∑ k, urnWeight α β A e k) /
      (1 + ∑ k, urnWeight α β A e k)) (Set.Ioo 0 1) ∧
    Tendsto (fun α ↦ (((m + 1 : ℕ) : ℝ) + ∑ k, urnWeight α β A e k) /
      (1 + ∑ k, urnWeight α β A e k)) (𝓝[>] 0) (𝓝 ((m + 1 : ℕ) : ℝ)) ∧
    (∀ j, Tendsto (fun α ↦ (choiceLaw α β A e (m + 1) {s | ∀ i, s i = j}).toReal) (𝓝[>] 0)
      (𝓝 (β (A j + e) / ∑ k, β (A k + e)))) ∧
    Tendsto (fun α ↦ (choiceLaw α β A e (m + 1) {s | ∃ j, ∀ i, s i = j}).toReal) (𝓝[>] 0)
      (𝓝 1) := by
  have hW := sum_weight_pos (A := A) (e := e) hβ
  refine ⟨fun α hα j ↦ ?_, fun α hα k ↦ ?_, fun α hα j ↦ ?_, fun k ↦ ?_, antitoneOn_factor hβ,
    tendsto_factor, fun j ↦ ?_, tendsto_choiceLaw_exists_const hβ⟩
  · have hG : choiceProb α β A e (fun i : Fin 0 ↦ i.elim0) j =
        β (A j + e) / ∑ k, β (A k + e) := by
      have hα0 := hα.1.ne'
      simp only [choiceProb, Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty,
        Nat.cast_zero, mul_zero, add_zero]
      rw [mul_div_mul_left _ _ hα0]
    refine ⟨?_, hG, ?_⟩
    · rw [integral_counts_choiceLaw hα.1 hα.2 hβ, urnWeight_div_sum hα.1 hα.2, hG]
    · field_simp
  · exact ⟨map_counts_choiceLaw hα.1 hα.2 hβ _ k,
      (lintegral_multinomialReal_dirichletMeasure (urnWeight_pos hα.1 hα.2 hβ) _ k).symm⟩
  · exact ⟨integral_counts_choiceLaw hα.1 hα.2 hβ _ j, variance_counts_choiceLaw hα.1 hα.2 hβ _ j⟩
  · refine (tendsto_dirichletMultinomialReal_one hβ _ k).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with α hα
    rw [map_counts_choiceLaw hα.1 hα.2 hβ, ENNReal.toReal_ofReal
      (dirichletMultinomialReal_nonneg (urnWeight_pos hα.1 hα.2 hβ) _ _)]
  · have hset : {s : Fin (m + 1) → Fin (m + 1) | ∀ i, s i = j} = {fun _ ↦ j} := by
      ext s
      simp [funext_iff]
    rw [hset]
    exact tendsto_choiceLaw_const hβ j

end Domains.Biology.PopulationGenetics.PrestigeBias
