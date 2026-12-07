/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LinearBirthDeath
public import MathlibExt.Probability.InfinitelyDivisible
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Mutant generations under bounded random fitness increments

Durrett, Foo, Leder, Mayberry and Michor's model of tumour progression with random fitness
values. Type-`0` cells number `Z₀(t) = V₀ e^{λ₀ t}`, with `λ₀ = a₀ - d₀ > 0` for birth rate `a₀`
and death rate `d₀`. Type-`(k-1)` cells produce type-`k` mutants at rate `u_k` per cell; each
mutation adds an independent increment with density `g` on `[0, b]` to the birth rate of the new
lineage (the death rate stays `d₀`), and each mutant founds a linear birth–death process.
Assumption `(∗)` of the source asks that `g` be continuous at `b` (from the left, `g` vanishing
right of `b`), that `g(b) > 0`, and that `g ≤ G` on `[0, b]`.

This file records the explicit objects of the source's bounded-increment results.

* `typicalExponent λ₀ b k` is `k + p_k = ∑_{j<k} (λ₀ + k b) / (λ₀ + j b)` and
  `mutationWeight λ₀ b u k` is `u_{1,k} = ∏_{j=1}^{k} u_j ^ (λ₀ / (λ₀ + (j - 1) b))`.
* `stepConst`, `limitConst`, `firstConst` and `poissonConst` are the constants `c_{h,j}`,
  `c_k(λ₀, b)`, `c_1(λ₀, b)` and `A_1(λ₀, b)`.
* `meanFrom b g u k λ r` is the iterated mean integral of the `k`-th generation descending from
  a founding population `e^{λ s}`.
* `firstClusterIntensity` is the clone-size intensity of the first generation at time `t`: in
  the source's Section 2, `Z₁(t)` is the sum, over the points `(s, x)` of a Poisson process with
  intensity `u₁ V₀ e^{λ₀ s} ds g(x) dx` on `[0, t] × [0, b]`, of independent birth–death clones
  with birth rate `a₀ + x` and death rate `d₀` started at time `s` from one cell. Its law is
  therefore `firstGenerationLaw`, the `compoundPoissonLaw` of that intensity.
* `firstScale a₀ d₀ b t = t ^ (1 + p) e^{-(λ₀ + b) t}` with `p = b / λ₀`, and
  `poissonMeanMeasure A α` is the measure on `(0, ∞)` with density `α A z^{-α-1}`.

## Main results

* `typicalExponent_one`, `nat_lt_typicalExponent`: `1 + p_1 = 1 + b / λ₀`, and `p_k > 0` for
  `λ₀ > 0`, `b > 0` and `k ≥ 1`, so the typical size `t^{-(k + p_k)} e^{(λ₀ + k b) t}` is
  smaller than the mean `t^{-k} e^{(λ₀ + k b) t}` by the factor `t^{p_k}`.
* `typicalExponent_succ`, `mutationWeight_succ`: the recursion
  `k + 1 + p_{k+1} = λ_{k+1} / λ₀ + (k + p_k)(λ₁)` and Eq. (4.2)
  `u_{1,k} = u₁ u_{2,k} ^ (λ₀ / λ₁)` used in the source's induction.
* `limitConst_eq_prod`, `limitConst_one`, `poissonConst_mul_Gamma`: the recursion for `c_k`
  unrolls to `∏_{j=1}^{k} (g(b) (λ_k / λ_{j-1}) c_{h,j}) ^ (λ₀ / λ_{j-1})`, gives Eq. (3.8) for
  `k = 1`, and `A_1 Γ(1 - α) = c_1` with `α = λ₀ / (λ₀ + b)`.
* `meanFrom_one`, `tendsto_meanFrom_one`: the first-generation mean integral in closed form in
  the time variable, and Theorem 1 for it.
* `poissonMeanMeasure_Ioi`: `μ(z, ∞) = A z^{-α}` for `z > 0`.

The limit theorems for the laws (Theorems 2 and 3) are stated in
`WantedExt.Biology.CancerGenomics.RandomFitnessGenerationsWanted`, and the `k`-th generation
mean (Theorem 4) is proved in
`Domains.Biology.CancerGenomics.RandomFitnessGenerationsMeanFromAsymptotics`. Theorem 5, the
Laplace limit of the `k`-th generation for `k ≥ 2`, needs the joint law of the higher
generations and is not formalized here.

## References

* R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, *Evolutionary dynamics of tumor
  progression with random fitness values*, Theoretical Population Biology 78 (2010), 54–66,
  <https://doi.org/10.1016/j.tpb.2010.05.001>; arXiv:1003.1927 (numbering of the preprint):
  Section 1.1 (assumption `(∗)`, Theorems 1–5), Section 2, Section 3 (Eqs. (3.1), (3.8), proof
  of Theorem 3) and Section 4 (Eqs. (4.1), (4.2), proof of Theorem 5).
* D. G. Kendall, *On the generalized "birth-and-death" process*, Ann. Math. Statist. 19 (1948),
  1–15.
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set Finset
open MathlibExt.Probability.LinearBirthDeath

namespace Domains.Biology.CancerGenomics.RandomFitnessGenerations

/-! ### Exponents and mutation-rate weights -/

/-- **Typical-size exponent of the `k`-th generation.** For net growth rate `λ₀`, maximal
fitness increment `b` and generation `k`,
`typicalExponent λ₀ b k = ∑_{j=0}^{k-1} (λ₀ + k b) / (λ₀ + j b)`,
the quantity written `k + p_k` in the source (Lean's `x / 0 = 0` convention applies).

Source: R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, *Evolutionary dynamics of tumor
progression with random fitness values*, Theor. Popul. Biol. 78 (2010); arXiv:1003.1927,
Section 1.1, the definition of `p_k` before Theorem 5. -/
noncomputable def typicalExponent (l₀ b : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range k, (l₀ + k * b) / (l₀ + j * b)

/-- **Mutation-rate weight of the `k`-th generation.** For mutation rates `u : ℕ → ℝ`, where
`u j` is the rate at which a type-`(j-1)` cell produces type-`j` mutants,
`mutationWeight λ₀ b u k = ∏_{j=1}^{k} u_j ^ (λ₀ / (λ₀ + (j - 1) b))`
with real powers (`Real.rpow`): the quantity `u_{1,k}` of the source.

Source: R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, Theor. Popul. Biol. 78 (2010);
arXiv:1003.1927, Section 1.1, the definition of `u_{1,k}` before Theorem 5. -/
noncomputable def mutationWeight (l₀ b : ℝ) (u : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ range k, u (j + 1) ^ (l₀ / (l₀ + j * b))

/-- **Value of the first typical-size exponent.** For `λ₀ ≠ 0`, `1 + p_1 = 1 + b / λ₀`, so
`p_1` is the exponent `p = b / λ₀` of Theorem 2.

Source: R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, Theor. Popul. Biol. 78 (2010);
arXiv:1003.1927, Section 1.1, Theorems 2 and 5. -/
theorem typicalExponent_one {l₀ : ℝ} (b : ℝ) (hl : l₀ ≠ 0) :
    typicalExponent l₀ b 1 = 1 + b / l₀ := by
  simp only [typicalExponent, Finset.sum_range_one, Nat.cast_zero, zero_mul, add_zero,
    Nat.cast_one, one_mul]
  field_simp

/-- **Typical sizes lag the mean by a polynomial factor.** For a net growth rate `λ₀ > 0`, a
maximal increment `b > 0` and a generation `k ≥ 1`, `k < k + p_k`, that is, `p_k > 0`.

Source: R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, Theor. Popul. Biol. 78 (2010);
arXiv:1003.1927, Section 1.1, the discussion after Theorem 4. -/
theorem nat_lt_typicalExponent {l₀ b : ℝ} {k : ℕ} (hl : 0 < l₀) (hb : 0 < b) (hk : 1 ≤ k) :
    (k : ℝ) < typicalExponent l₀ b k := by
  have hne : (range k).Nonempty := ⟨0, Finset.mem_range.2 (by omega)⟩
  calc (k : ℝ) = ∑ _j ∈ range k, (1 : ℝ) := by simp
    _ < typicalExponent l₀ b k := by
      refine Finset.sum_lt_sum_of_nonempty hne fun j hj => ?_
      have hjk : (j : ℝ) < k := by exact_mod_cast Finset.mem_range.1 hj
      have hpos : 0 < l₀ + j * b := by positivity
      rw [one_lt_div hpos]
      nlinarith

/-- **Recursion of the typical-size exponents.** For every net growth rate `λ₀`, increment `b`
and generation `k`,
`k + 1 + p_{k+1} = (λ₀ + (k + 1) b) / λ₀ + (k + p_k)(λ₀ + b)`,
where `(k + p_k)(λ₀ + b)` is the exponent for founders of net growth rate `λ₀ + b`.

Source: R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, Theor. Popul. Biol. 78 (2010);
arXiv:1003.1927, Section 4, proof of Theorem 5 (`(k + p_k) - (k - 1 + p_{k-1}(b))`). -/
theorem typicalExponent_succ (l₀ b : ℝ) (k : ℕ) :
    typicalExponent l₀ b (k + 1) = (l₀ + (k + 1) * b) / l₀ + typicalExponent (l₀ + b) b k := by
  rw [typicalExponent, Finset.sum_range_succ', typicalExponent, add_comm]
  push_cast
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    congr 1 <;> ring

/- `(∏ f) ^ y = ∏ f ^ y` for nonnegative factors. -/
private theorem prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i)
    (y : ℝ) : (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, f i ^ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/- `(e₁ / D) * (λ / e₁) = λ / D` for `e₁ ≠ 0`. -/
private theorem div_mul_div_cancel_mid {e D l : ℝ} (he : e ≠ 0) : e / D * (l / e) = l / D := by
  rw [div_mul_div_comm, mul_comm e l, mul_div_mul_right _ _ he]

/-- **Recursion of the mutation-rate weights (Eq. (4.2)).** For nonnegative mutation rates
`u j ≥ 0`, a net growth rate `λ₀ ≠ 0` with `λ₁ = λ₀ + b ≠ 0`, and a generation `k`,
`u_{1,k+1} = u₁ · u_{2,k+1} ^ (λ₀ / λ₁)`, where
`u_{2,k+1} = mutationWeight λ₁ b (fun j => u (j + 1)) k`
is the weight of the generations after the first, founded at net growth rate `λ₁`.

Source: R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, Theor. Popul. Biol. 78 (2010);
arXiv:1003.1927, Section 4, Eq. (4.2). -/
theorem mutationWeight_succ {l₀ b : ℝ} {u : ℕ → ℝ} (hl : l₀ ≠ 0) (hl₁ : l₀ + b ≠ 0)
    (hu : ∀ j, 0 ≤ u j) (k : ℕ) :
    mutationWeight l₀ b u (k + 1) =
      u 1 * mutationWeight (l₀ + b) b (fun j => u (j + 1)) k ^ (l₀ / (l₀ + b)) := by
  rw [mutationWeight, Finset.prod_range_succ', mutationWeight,
    prod_rpow _ _ (fun j _ => Real.rpow_nonneg (hu _) _), mul_comm]
  congr 1
  · simp [div_self hl]
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Real.rpow_mul (hu _), div_mul_div_cancel_mid hl₁]
    congr 2
    push_cast
    ring

/-! ### Limit constants -/

/-- **One-generation step constant.** For a birth rate `a`, a net growth rate `λ` and an
increment `b`, with `c = λ / (λ + b)`,
`stepConst a λ b = (1 / λ) ((a + b) / (λ + b)) ^ (c - 1) Γ(1 + c) Γ(1 - c)`
(real powers, `Real.Gamma`). For `a = a₀ + (j - 1) b` and `λ = λ₀ + (j - 1) b` it is the
source's `c_{h,j}`.

Source: R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, Theor. Popul. Biol. 78 (2010);
arXiv:1003.1927, Section 4, the definition of `c_{h,j}` after the proof of Theorem 5. -/
noncomputable def stepConst (a l b : ℝ) : ℝ :=
  1 / l * ((a + b) / (l + b)) ^ (-1 + l / (l + b)) * Gamma (1 + l / (l + b)) *
    Gamma (1 - l / (l + b))

/-- **Limit constant of the `k`-th generation.** For `g_b = g(b)`, an increment `b`, and the
birth rate `a` and net growth rate `λ` of the founding type,
`limitConst g_b b 0 a λ = 1` and `limitConst g_b b (k + 1) a λ = g_b q · stepConst a λ b · C ^ e`
with `q = (λ + (k + 1) b) / λ`, `e = λ / (λ + b)` and `C = limitConst g_b b k (a + b) (λ + b)`
(real powers): the recursion for `c_k(λ₀, b)` in the source's proof of Theorem 5.

Source: R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, Theor. Popul. Biol. 78 (2010);
arXiv:1003.1927, Section 4, proof of Theorem 5 and the display after it. -/
noncomputable def limitConst (gb b : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | k + 1, a, l => gb * ((l + (k + 1) * b) / l) * stepConst a l b *
      limitConst gb b k (a + b) (l + b) ^ (l / (l + b))

/-- **First-generation limit constant (Eq. (3.8)).** For `g_b = g(b)`, a birth rate `a`, a net
growth rate `λ` and an increment `b`, with `c = λ / (λ + b)`,
`firstConst g_b a λ b = (g_b / λ) ((a + b) / (λ + b)) ^ (-b / (λ + b)) Γ(c) Γ(1 - c)`
(real powers, `Real.Gamma`): the constant `c_1(λ₀, b)` of Theorem 2.

Source: R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, Theor. Popul. Biol. 78 (2010);
arXiv:1003.1927, Section 3, Eq. (3.8). -/
noncomputable def firstConst (gb a l b : ℝ) : ℝ :=
  gb / l * ((a + b) / (l + b)) ^ (-b / (l + b)) * Gamma (l / (l + b)) * Gamma (1 - l / (l + b))

/-- **Constant of the Poisson limit of the first generation.** For `g_b = g(b)`, a birth rate
`a`, a net growth rate `λ` and an increment `b`,
`poissonConst g_b a λ b = (g_b / λ) ((λ + b) / (a + b)) ^ (b / (λ + b)) Γ(λ / (λ + b))`
(real powers, `Real.Gamma`): the constant `A_1(λ₀, b)` of Theorem 3.

Source: R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, Theor. Popul. Biol. 78 (2010);
arXiv:1003.1927, Section 3, end of the proof of Theorem 3. -/
noncomputable def poissonConst (gb a l b : ℝ) : ℝ :=
  gb / l * ((l + b) / (a + b)) ^ (b / (l + b)) * Gamma (l / (l + b))

/- The step constant is nonnegative for `λ > 0`, `b ≥ 0` and `a ≥ 0`. -/
private theorem stepConst_nonneg {a l b : ℝ} (ha : 0 ≤ a) (hl : 0 < l) (hb : 0 ≤ b) :
    0 ≤ stepConst a l b := by
  have hc0 : 0 ≤ l / (l + b) := by positivity
  have hc1 : l / (l + b) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  unfold stepConst
  have h1 : 0 ≤ ((a + b) / (l + b)) ^ (-1 + l / (l + b)) := Real.rpow_nonneg (by positivity) _
  have h2 : 0 ≤ Gamma (1 + l / (l + b)) := Real.Gamma_nonneg_of_nonneg (by linarith)
  have h3 : 0 ≤ Gamma (1 - l / (l + b)) := Real.Gamma_nonneg_of_nonneg (by linarith)
  have h0 : 0 ≤ 1 / l := by positivity
  positivity

/-- **Unrolled form of the `k`-th limit constant.** For `g(b) ≥ 0`, an increment `b ≥ 0`, a
birth rate `a₀ ≥ 0`, a net growth rate `λ₀ > 0` and a generation `k`, with `λ_j = λ₀ + j b`
and `a_j = a₀ + j b`,
`c_k(λ₀, b) = ∏_{j=1}^{k} (g(b) (λ_k / λ_{j-1}) c_{h,j}) ^ (λ₀ / λ_{j-1})`,
where `c_{h,j} = stepConst a_{j-1} λ_{j-1} b`. For `k = 1` it is `firstConst` (`limitConst_one`).

Source: R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, Theor. Popul. Biol. 78 (2010);
arXiv:1003.1927, Section 4, the recursion for `c_k(λ₀, b)` after the proof of Theorem 5. -/
theorem limitConst_eq_prod {gb b : ℝ} (hg : 0 ≤ gb) (hb : 0 ≤ b) (k : ℕ) :
    ∀ {a₀ l₀ : ℝ}, 0 ≤ a₀ → 0 < l₀ → limitConst gb b k a₀ l₀ =
      ∏ j ∈ range k, (gb * ((l₀ + k * b) / (l₀ + j * b)) *
        stepConst (a₀ + j * b) (l₀ + j * b) b) ^ (l₀ / (l₀ + j * b)) := by
  induction k with
  | zero => intro a₀ l₀ _ _; simp [limitConst]
  | succ k ih =>
    intro a₀ l₀ ha hl
    have hl₁ : 0 < l₀ + b := by linarith
    rw [limitConst, ih (by linarith) hl₁, Finset.prod_range_succ',
      prod_rpow _ _ (fun j _ => Real.rpow_nonneg (mul_nonneg (mul_nonneg hg (by positivity))
        (stepConst_nonneg (by positivity) (by positivity) hb)) _), mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [← Real.rpow_mul (mul_nonneg (mul_nonneg hg (by positivity))
        (stepConst_nonneg (by positivity) (by positivity) hb)), div_mul_div_cancel_mid hl₁.ne']
      push_cast
      congr 2
      · congr 2 <;> ring
      · congr 1 <;> ring
      · ring
    · simp [div_self hl.ne']

/-- **Recursion at the first generation gives Eq. (3.8).** For `λ > 0` and `b ≥ 0`, the
recursion gives `c_1 = limitConst g_b b 1 a λ = firstConst g_b a λ b`.

Source: R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, Theor. Popul. Biol. 78 (2010);
arXiv:1003.1927, Section 3, Eq. (3.8), and Section 4, proof of Theorem 5. -/
theorem limitConst_one (gb a : ℝ) {l b : ℝ} (hl : 0 < l) (hb : 0 ≤ b) :
    limitConst gb b 1 a l = firstConst gb a l b := by
  have hlb : 0 < l + b := by linarith
  have hc : l / (l + b) ≠ 0 := (div_pos hl hlb).ne'
  have he : -1 + l / (l + b) = -b / (l + b) := by field_simp; ring
  simp only [limitConst, stepConst, firstConst, Real.one_rpow, mul_one, Nat.cast_zero, zero_add,
    one_mul, he]
  rw [add_comm 1 (l / (l + b)), Real.Gamma_add_one hc]
  field_simp

/-- **The Poisson constant matches the Laplace limit.** For `λ > 0`, `b ≥ 0` and `a ≥ 0`, with
`α = λ / (λ + b)`, `A_1 Γ(1 - α) = c_1`: `poissonConst g_b a λ b · Γ(1 - α) = firstConst g_b a λ b`.

Source: R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, Theor. Popul. Biol. 78 (2010);
arXiv:1003.1927, Section 3, Eq. (3.8) and the proof of Theorem 3. -/
theorem poissonConst_mul_Gamma (gb : ℝ) {a l b : ℝ} (ha : 0 ≤ a) (hl : 0 < l) (hb : 0 ≤ b) :
    poissonConst gb a l b * Gamma (1 - l / (l + b)) = firstConst gb a l b := by
  have hx : 0 ≤ (a + b) / (l + b) := by positivity
  have h : ((l + b) / (a + b)) ^ (b / (l + b)) = ((a + b) / (l + b)) ^ (-b / (l + b)) := by
    rw [← inv_div, Real.inv_rpow hx, neg_div, Real.rpow_neg hx]
  rw [poissonConst, firstConst, h]

/-! ### Mean integrals -/

/-- **Iterated mean integrals of the mutant generations.** For an increment density `g` on
`[0, b]` and mutation rates `u : ℕ → ℝ`, `meanFrom b g u 0 λ r = exp (λ r)` and
`meanFrom b g u (k + 1) λ r = u 1 ∫_0^b g(x) ∫_0^r e^{λ s} M(λ + x, r - s) ds dx`
(interval integrals), where `M = meanFrom b g (fun j => u (j + 1)) k`.

Source: R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, Theor. Popul. Biol. 78 (2010);
arXiv:1003.1927, the mean integrals (3.1) and (4.1). -/
noncomputable def meanFrom (b : ℝ) (g : ℝ → ℝ) : (ℕ → ℝ) → ℕ → ℝ → ℝ → ℝ
  | _, 0, l, r => exp (l * r)
  | u, k + 1, l, r => u 1 * ∫ x in (0 : ℝ)..b, g x * ∫ s in (0 : ℝ)..r,
      exp (l * s) * meanFrom b g (fun j => u (j + 1)) k (l + x) (r - s)

/- `∫_0^r e^{-x s} ds = (1 - e^{-x r}) / x` for `x ≠ 0`. -/
private theorem integral_exp_neg_mul {x : ℝ} (hx : x ≠ 0) (r : ℝ) :
    ∫ s in (0 : ℝ)..r, exp (-(x * s)) = (1 - exp (-(x * r))) / x := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) r,
      HasDerivAt (fun s => -exp (-(x * s)) / x) (exp (-(x * s))) s := by
    intro s _
    have h1 : HasDerivAt (fun s => -(x * s)) (-x) s := by
      have h := (hasDerivAt_id s).const_mul (-x)
      simp only [id, mul_one] at h
      convert h using 1
      funext s
      ring
    have h2 := h1.exp.neg.div_const x
    convert h2 using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [mul_zero, neg_zero, exp_zero]
  ring

/-- **The first-generation mean integral in closed form in time.** For every increment bound
`b`, density `g`, rates `u`, net growth rate `λ` and time `r`,
`meanFrom b g u 1 λ r = u 1 ∫_0^b g(x) e^{(λ + x) r} (1 - e^{-x r}) / x dx`
(the integrand at the null point `x = 0` does not matter).

Source: R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, Theor. Popul. Biol. 78 (2010);
arXiv:1003.1927, Section 3, Eq. (3.1). -/
theorem meanFrom_one (b : ℝ) (g : ℝ → ℝ) (u : ℕ → ℝ) (l r : ℝ) :
    meanFrom b g u 1 l r =
      u 1 * ∫ x in (0 : ℝ)..b, g x * (exp ((l + x) * r) * ((1 - exp (-(x * r))) / x)) := by
  simp only [meanFrom]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have h0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    simp [ae_iff, measure_singleton]
  filter_upwards [h0] with x hx _
  congr 1
  have : (fun s => exp (l * s) * exp ((l + x) * (r - s))) =
      fun s => exp ((l + x) * r) * exp (-(x * s)) := by
    funext s
    rw [← exp_add, ← exp_add]
    ring_nf
  rw [this, intervalIntegral.integral_const_mul, integral_exp_neg_mul hx]

/- `0 ≤ (1 - e^{-x t}) / x` for `x, t ≥ 0`. -/
private theorem ratio_nonneg {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ (1 - exp (-(x * t))) / x :=
  div_nonneg (sub_nonneg.2 (exp_le_one_iff.2 (by nlinarith))) hx

/- `(1 - e^{-x t}) / x ≤ t` for `x, t ≥ 0`. -/
private theorem ratio_le {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    (1 - exp (-(x * t))) / x ≤ t := by
  rcases hx.eq_or_lt with rfl | hx
  · simpa using ht
  · rw [div_le_iff₀ hx]
    linarith [add_one_le_exp (-(x * t))]

/- `(1 - e^{-x t}) / x ≤ 1 / x` for `x > 0`. -/
private theorem ratio_le_inv {x t : ℝ} (hx : 0 < x) : (1 - exp (-(x * t))) / x ≤ 1 / x :=
  div_le_div_of_nonneg_right (by linarith [exp_pos (-(x * t))]) hx.le

/-- **Asymptotics of the first-generation mean integral (Theorem 1).** Let `V₀ > 0`, `b > 0`,
`u₁ = u 1 > 0` and let `g` be measurable with `0 ≤ g ≤ G` on `[0, b]`, continuous at `b` from
the left, and `g(b) > 0`. Then for every net growth rate `λ₀`, the mean integral `V₀ M₁(t)`,
`M₁ = meanFrom b g u 1 λ₀`, satisfies
`V₀ M₁(t) ∼ V₀ u₁ g(b) e^{(λ₀ + b) t} / (b t)` as `t → ∞`.

Source: R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, Theor. Popul. Biol. 78 (2010);
arXiv:1003.1927, Section 1.1, Theorem 1, proved in Section 3 from Eq. (3.1). -/
theorem tendsto_meanFrom_one {V₀ l₀ b G : ℝ} {g : ℝ → ℝ} {u : ℕ → ℝ} (hV₀ : 0 < V₀)
    (hb : 0 < b) (hu : 0 < u 1) (hgm : Measurable g) (hg : ∀ x ∈ Icc 0 b, 0 ≤ g x ∧ g x ≤ G)
    (hgc : ContinuousWithinAt g (Iic b) b) (hgb : 0 < g b) :
    Tendsto (fun t : ℝ => V₀ * meanFrom b g u 1 l₀ t /
      (V₀ * u 1 * g b / (b * t) * exp ((l₀ + b) * t))) atTop (𝓝 1) := by
  have hG : 0 ≤ G := (hg b ⟨hb.le, le_rfl⟩).1.trans (hg b ⟨hb.le, le_rfl⟩).2
  set f : ℝ → ℝ → ℝ := fun t x =>
    g x * (t * exp (-((b - x) * t)) * ((1 - exp (-(x * t))) / x)) with hf
  set F : ℝ → ℝ → ℝ := fun t y =>
    g (b - y / t) * (exp (-y) * ((1 - exp (-((b - y / t) * t))) / (b - y / t))) with hF
  have hfm : ∀ t, Measurable (f t) := fun t => by simp only [hf]; fun_prop
  have hFm : ∀ t, Measurable (F t) := fun t => by simp only [hF]; fun_prop
  -- integrability on `[0, b]`
  have hint : ∀ t, 0 ≤ t → IntervalIntegrable (f t) volume 0 b := by
    intro t ht
    refine IntervalIntegrable.mono_fun' (g := fun _ => G * (t * t)) intervalIntegrable_const
      (hfm t).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun x hx => ?_)
    rw [uIoc_of_le hb.le] at hx
    obtain ⟨g0, gG⟩ := hg x ⟨hx.1.le, hx.2⟩
    have he : exp (-((b - x) * t)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [hx.2])
    have hR := ratio_le hx.1.le ht
    have hR' := ratio_nonneg hx.1.le ht
    have h1 : t * exp (-((b - x) * t)) * ((1 - exp (-(x * t))) / x) ≤ t * t :=
      calc _ ≤ t * 1 * t := mul_le_mul (mul_le_mul_of_nonneg_left he ht) hR hR' (by positivity)
        _ = t * t := by ring
    have h0 : 0 ≤ f t x := by simp only [hf]; positivity
    change ‖f t x‖ ≤ G * (t * t)
    rw [Real.norm_of_nonneg h0]
    exact mul_le_mul gG h1 (by positivity) hG
  -- the part `x ≤ b / 2` is negligible
  have hA : Tendsto (fun t => ∫ x in (0 : ℝ)..b / 2, f t x) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => (b / 2 * t) ^ 2 * exp (-(b / 2 * t))) atTop (𝓝 0) :=
      (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
        (tendsto_id.const_mul_atTop (by positivity))
    have h2 : Tendsto (fun t : ℝ => G * (t * t * exp (-(b / 2 * t))) * |b / 2 - 0|) atTop
        (𝓝 0) := by
      have := ((h1.div_const ((b / 2) ^ 2)).const_mul G).mul_const |b / 2 - 0|
      simp only [zero_div, mul_zero, zero_mul] at this
      refine this.congr fun t => ?_
      field_simp
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [eventually_ge_atTop 0] with t ht
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [uIoc_of_le (by positivity)] at hx
    obtain ⟨g0, gG⟩ := hg x ⟨hx.1.le, by linarith [hx.2]⟩
    have he : exp (-((b - x) * t)) ≤ exp (-(b / 2 * t)) :=
      exp_le_exp.2 (by nlinarith [hx.2])
    have hR := ratio_le hx.1.le ht
    have hR' := ratio_nonneg hx.1.le ht
    have h1 : t * exp (-((b - x) * t)) * ((1 - exp (-(x * t))) / x) ≤
        t * t * exp (-(b / 2 * t)) :=
      calc _ ≤ t * exp (-(b / 2 * t)) * t :=
            mul_le_mul (mul_le_mul_of_nonneg_left he ht) hR hR' (by positivity)
        _ = t * t * exp (-(b / 2 * t)) := by ring
    have h0 : 0 ≤ f t x := by simp only [hf]; positivity
    rw [Real.norm_of_nonneg h0]
    exact mul_le_mul gG h1 (by positivity) hG
  -- the part `x ≥ b / 2`, after `x = b - y / t`
  have hBeq : ∀ t, 0 < t →
      ∫ x in b / 2..b, f t x = ∫ y in Ioi 0, (Iic (b * t / 2)).indicator (F t) y := by
    intro t ht
    have h := intervalIntegral.integral_comp_sub_div (f := f t) (a := 0) (b := b * t / 2)
      ht.ne' b
    have e1 : b - b * t / 2 / t = b / 2 := by field_simp; ring
    have e2 : b - 0 / t = b := by simp
    rw [e1, e2, smul_eq_mul] at h
    rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic,
      ← intervalIntegral.integral_of_le (by positivity)]
    have h2 : ∫ y in (0 : ℝ)..b * t / 2, F t y =
        t⁻¹ * ∫ y in (0 : ℝ)..b * t / 2, f t (b - y / t) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1
      funext y
      simp only [hf, hF]
      rw [show (b - (b - y / t)) * t = y by field_simp; ring]
      field_simp
    rw [h2, h]
    field_simp
  have hB : Tendsto (fun t => ∫ y in Ioi 0, (Iic (b * t / 2)).indicator (F t) y) atTop
      (𝓝 (∫ y in Ioi 0, g b * (exp (-y) * (1 / b)))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => G * (exp (-y) * (2 / b)))
      (Eventually.of_forall fun t => ((hFm t).indicator measurableSet_Iic).aestronglyMeasurable)
      ?_ (((integrableOn_exp_neg_Ioi 0).mul_const _).const_mul _) ?_
    · filter_upwards [eventually_gt_atTop 0] with t ht
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy => ?_)
      by_cases hyc : y ∈ Iic (b * t / 2)
      · rw [indicator_of_mem hyc]
        have hyt : y / t ≤ b / 2 := by
          rw [div_le_iff₀ ht]
          have := Set.mem_Iic.1 hyc
          linarith
        have hyt0 : 0 ≤ y / t := div_nonneg (le_of_lt hy) ht.le
        have hx0 : 0 < b - y / t := by linarith
        obtain ⟨g0, gG⟩ := hg (b - y / t) ⟨hx0.le, by linarith⟩
        have hR' := ratio_nonneg hx0.le ht.le
        have hR : (1 - exp (-((b - y / t) * t))) / (b - y / t) ≤ 2 / b :=
          (ratio_le_inv hx0).trans (by rw [div_le_div_iff₀ hx0 hb]; linarith)
        have h0 : 0 ≤ F t y := by simp only [hF]; positivity
        rw [Real.norm_of_nonneg h0]
        exact mul_le_mul gG (mul_le_mul_of_nonneg_left hR (exp_pos _).le) (by positivity) hG
      · rw [indicator_of_notMem hyc, norm_zero]
        positivity
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y _ => ?_)
      have hev : ∀ᶠ t in atTop, F t y = (Iic (b * t / 2)).indicator (F t) y := by
        have hlin := (tendsto_id.const_mul_atTop hb).atTop_div_const (two_pos (α := ℝ))
        filter_upwards [hlin.eventually_ge_atTop y] with t ht
        exact (indicator_of_mem (Set.mem_Iic.2 (by simpa using ht)) _).symm
      refine Tendsto.congr' hev ?_
      have hd : Tendsto (fun t : ℝ => b - y / t) atTop (𝓝 b) := by
        simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := y)).div_atTop tendsto_id)
      have hx : Tendsto (fun t : ℝ => b - y / t) atTop (𝓝[≤] b) := by
        refine tendsto_nhdsWithin_iff.2 ⟨hd, ?_⟩
        filter_upwards [eventually_gt_atTop 0] with t ht
        exact Set.mem_Iic.2 (by have := div_nonneg (le_of_lt ‹0 < y›) ht.le; linarith)
      have he : Tendsto (fun t : ℝ => exp (-((b - y / t) * t))) atTop (𝓝 0) := by
        refine tendsto_exp_neg_atTop_nhds_zero.comp ?_
        refine (tendsto_atTop_add_const_right _ (-y) (tendsto_id.const_mul_atTop hb)).congr' ?_
        filter_upwards [eventually_gt_atTop 0] with t ht
        simp only [id]
        field_simp
        ring
      rw [show g b * (exp (-y) * (1 / b)) = g b * (exp (-y) * ((1 - 0) / b)) by ring]
      exact (hgc.tendsto.comp hx).mul
        (tendsto_const_nhds.mul ((tendsto_const_nhds.sub he).div hd hb.ne'))
  have hBval : ∫ y in Ioi 0, g b * (exp (-y) * (1 / b)) = g b / b := by
    rw [integral_const_mul, integral_mul_const, integral_exp_neg_Ioi_zero]
    ring
  have hB' : Tendsto (fun t => ∫ x in b / 2..b, f t x) atTop (𝓝 (g b / b)) := by
    rw [← hBval]
    refine hB.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact (hBeq t ht).symm
  have hJ : Tendsto (fun t => ∫ x in (0 : ℝ)..b, f t x) atTop (𝓝 (g b / b)) := by
    have := hA.add hB'
    rw [zero_add] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have hsub : uIcc 0 (b / 2) ⊆ uIcc 0 b :=
      Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le (by positivity) (by linarith))
    have hsub' : uIcc (b / 2) b ⊆ uIcc 0 b :=
      Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le (by positivity) (by linarith)) Set.right_mem_uIcc
    exact intervalIntegral.integral_add_adjacent_intervals ((hint t ht).mono_set hsub)
      ((hint t ht).mono_set hsub')
  have hlim := hJ.const_mul (b / g b)
  rw [show b / g b * (g b / b) = 1 by field_simp] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [meanFrom_one]
  have hE : ∫ x in (0 : ℝ)..b, g x * (exp ((l₀ + x) * t) * ((1 - exp (-(x * t))) / x)) =
      exp ((l₀ + b) * t) / t * ∫ x in (0 : ℝ)..b, f t x := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext x
    simp only [hf]
    rw [show exp ((l₀ + x) * t) = exp ((l₀ + b) * t) * exp (-((b - x) * t)) by
      rw [← exp_add]; congr 1; ring]
    field_simp
  rw [hE]
  have := hV₀.ne'
  have := hu.ne'
  have := hgb.ne'
  have := hb.ne'
  have := ht.ne'
  field_simp

/-! ### First-generation laws -/

/-- **Compound Poisson law on `ℕ`.** For a measure `η` on `ℕ` with total mass `m = η.real univ`,
`compoundPoissonLaw η = ∑_{n ≥ 0} (e^{-m} / n!) η^{*n}`
with the convolution powers `Measure.convPow`; an infinite `η` has `m = 0` by the convention of
`ENNReal.toReal`.

Source: R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, Theor. Popul. Biol. 78 (2010);
arXiv:1003.1927, Section 2 (`Z₁(t)` as the sum, over the points of a Poisson process, of
independent clone sizes) and Section 1.1 (the Laplace transform of `Z₁(t)` after Theorem 2). -/
noncomputable def compoundPoissonLaw (η : Measure ℕ) : Measure ℕ :=
  Measure.sum fun n : ℕ => ENNReal.ofReal (exp (-η.real univ) / n.factorial) • η.convPow n

/-- **Clone-size intensity of the first generation.** For an initial size `V₀`, a type-0 birth
rate `a₀` and death rate `d₀`, a type-1 mutation rate `u₁`, an increment density `g` on `[0, b]`
and a time `t`, `firstClusterIntensity V₀ a₀ d₀ u₁ b g t` is the measure on `ℕ` whose mass at `n`
is the positive part of
`u₁ V₀ ∫_0^t ∫_0^b e^{(a₀ - d₀) s} g(x) P(a₀ + x, d₀, t - s; n) dx ds`,
where `P(a, d, r; ·) = prob a d r` is Kendall's law at time `r` of a linear birth–death process
with birth rate `a` and death rate `d` started from one cell.

Source: R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, Theor. Popul. Biol. 78 (2010);
arXiv:1003.1927, Section 2; D. G. Kendall, Ann. Math. Statist. 19 (1948). -/
noncomputable def firstClusterIntensity (V₀ a₀ d₀ u₁ b : ℝ) (g : ℝ → ℝ) (t : ℝ) : Measure ℕ :=
  Measure.sum fun n : ℕ => ENNReal.ofReal (u₁ * V₀ * ∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..b,
    exp ((a₀ - d₀) * s) * g x * prob (a₀ + x) d₀ (t - s) n) • Measure.dirac n

/-- **Law of the first-generation size.** `firstGenerationLaw V₀ a₀ d₀ u₁ b g t` is
`compoundPoissonLaw (firstClusterIntensity V₀ a₀ d₀ u₁ b g t)`.

Source: R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, Theor. Popul. Biol. 78 (2010);
arXiv:1003.1927, Section 2 and Section 3, proof of Theorem 2. -/
noncomputable def firstGenerationLaw (V₀ a₀ d₀ u₁ b : ℝ) (g : ℝ → ℝ) (t : ℝ) : Measure ℕ :=
  compoundPoissonLaw (firstClusterIntensity V₀ a₀ d₀ u₁ b g t)

/-- **Normalization of the first generation.** For a birth rate `a₀`, a death rate `d₀`, an
increment bound `b` and a time `t`, with `λ₀ = a₀ - d₀` and `p = b / λ₀`,
`firstScale a₀ d₀ b t = t ^ (1 + p) e^{-(λ₀ + b) t}` (real power).

Source: R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, Theor. Popul. Biol. 78 (2010);
arXiv:1003.1927, Section 1.1, Theorem 2. -/
noncomputable def firstScale (a₀ d₀ b t : ℝ) : ℝ :=
  t ^ (1 + b / (a₀ - d₀)) * exp (-((a₀ - d₀ + b) * t))

/-- **Power-law mean measure.** For `A` and `α`, `poissonMeanMeasure A α` is the measure on `ℝ`
with density `z ↦ α A z ^ (-(α + 1))` (positive part, real power) on `(0, ∞)` and no mass on
`(-∞, 0]`.

Source: R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, Theor. Popul. Biol. 78 (2010);
arXiv:1003.1927, Section 1.1, Theorem 3. -/
noncomputable def poissonMeanMeasure (A α : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun z => ENNReal.ofReal (α * A * z ^ (-(α + 1)))

/-- **Tail of the power-law mean measure.** For `α > 0`, `A ≥ 0` and `z > 0`,
`poissonMeanMeasure A α (z, ∞) = A z ^ (-α)`.

Source: R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, Theor. Popul. Biol. 78 (2010);
arXiv:1003.1927, Section 1.1, Theorem 3. -/
theorem poissonMeanMeasure_Ioi {A α z : ℝ} (hα : 0 < α) (hA : 0 ≤ A) (hz : 0 < z) :
    poissonMeanMeasure A α (Ioi z) = ENNReal.ofReal (A * z ^ (-α)) := by
  rw [poissonMeanMeasure, withDensity_apply _ measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Ioi, max_eq_left hz.le]
  have hlt : -(α + 1) < -1 := by linarith
  have hint : IntegrableOn (fun y : ℝ => α * A * y ^ (-(α + 1))) (Ioi z) :=
    (integrableOn_Ioi_rpow_of_lt hlt hz).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · congr 1
    rw [integral_const_mul, integral_Ioi_rpow_of_lt hlt hz]
    have : -(α + 1) + 1 = -α := by ring
    rw [this]
    field_simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have : 0 < y := hz.trans hy
    positivity

end Domains.Biology.CancerGenomics.RandomFitnessGenerations
