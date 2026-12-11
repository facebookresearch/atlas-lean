/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.RandomWalkPrior
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gamma

/-!
# The skygrid multilocus coalescent model

Gill et al. (2013) estimate an effective population size trajectory `N_e(t)` from the genealogies of
`J` unlinked loci sampled from one population, `t` being time backward from the most recent sample
in the time units of the genealogies. In their model `k` lineages coalesce at rate
`C(k, 2) / N_e(t)` (Gill et al. 2013, equation (5)); in units of `2N` generations, as for
`MathlibExt.Biology.PopulationGenetics.Coalescent.KingmanTimes`, the constant size `N_e = 1` gives
Kingman's rates `C(k, 2)`. The size is piecewise constant on a grid `0 < x₁ < ⋯ < x_M = T` with
cutoff `T` (equally spaced in their basic form): `N_e(t) = exp γ_k` for `x_{k - 1} < t ≤ x_k`
(`x₀ = 0`, `k ≤ M`) and `N_e(t) = exp γ_{M + 1}` for `t > x_M`. Here the grid points are
`x : Fin M → ℝ`, `x i` standing for `x_{i + 1}`, and the log sizes are `γ : Fin (M + 1) → ℝ`, `γ k`
standing for `γ_{k + 1}`; `M` is the number of grid points, as in the source, not a number of gene
copies. The cell `cell x t` of a time `t` is the number of grid points below `t`, and
`popSize x γ t = exp (γ (cell x t))`; for a nondecreasing grid, `cell_eq_iff` shows that the cells
are these intervals.

A genealogy enters through its intervals between consecutive sampling and coalescent times
(`LineageInterval`): their start and end, their number `n` of lineages and whether they end in a
coalescence. Splitting them at the grid points gives parts on which `N_e` and `n` are constant.
Following Griffiths and Tavaré (1994), as Gill et al. (2013, equations (5) and (6)) do, a part of
length `Δ` in the cell `k` contributes `(C(n, 2) / exp γ_k) ^ δ exp (-C(n, 2) Δ / exp γ_k)`, where
`δ = 1` if it ends in a coalescence and `δ = 0` otherwise. As Gill et al. take the genealogies to
be independent given the sizes, the multilocus likelihood (`likelihood`) is the product of these
factors over the parts, the intervals and the loci. On `γ` the model puts the first-order
random-walk prior with precision `τ`, `τ ^ (M / 2) exp (-(τ / 2) ∑_{k = 1}^{M} (γ_{k + 1} - γ_k)²)`
(`ProbabilityTheory.randomWalkPriorDensity`), and on `τ` a gamma prior; `posterior` is the product
of the likelihood and these priors. With sequence data, the genealogies are latent and the
coalescent acts as their prior (Gill et al. 2013, equation (24)). There it enters through the
probability of a labelled genealogy, in which the coalescing pair matters: Gill et al. (2013,
equations (7)–(12)) put `1 / N_e` in place of each factor `C(n, 2) / N_e`, which gives
`exp (∑_k (-c_k γ_k - β_k exp (-γ_k)))` (their equation (12)); by
`likelihood_eq_coalConstant_mul_exp` below, the likelihood is `coalConstant g` times it.

## Main results

* `likelihood_eq_coalConstant_mul_exp`: **grouping by grid cell**, the likelihood is
  `coalConstant g · exp (∑_k (-c_k γ_k - β_k exp (-γ_k)))`, where `c_k` (`coalCount`) counts the
  coalescences in the cell `k` over all loci, `β_k` (`exposure`) sums `C(n, 2) Δ` over the parts in
  that cell, and `coalConstant g` is the product of `C(n, 2)` over the coalescences; `β_k ≥ 0`
  (`exposure_nonneg`), and `log_likelihood_eq_add_sum` takes the logarithm when
  `coalConstant g ≠ 0`.
* `concaveOn_log_likelihood`: the log-likelihood is concave in `γ`;
  `concaveOn_log_likelihood_update` gives its concavity in each `γ_k`, and
  `deriv_deriv_log_likelihood_update` its second derivative `-β_k exp (-γ_k)` in `γ_k`, which is
  `≤ 0` by `exposure_nonneg`, when every interval ending in a coalescence has at least two
  lineages.
* `intervalLikelihood_eq_integral`: for an interval from `t₀` to `t₁ ≥ t₀`, the factors of its
  parts multiply to `(C(n, 2) / N_e(t₁)) ^ δ exp (-C(n, 2) ∫_{t₀}^{t₁} dt / N_e(t))`, the
  variable-size coalescent form of Gill et al. (2013, equation (5)); `sum_cellLength`: the parts of
  an interval add up to it.
* `cell_eq_iff`: the cells of a nondecreasing grid.

For the prior, `ProbabilityTheory.randomWalkPriorDensity_eq_lapMatrix` writes it as
`τ ^ (M / 2) exp (-(τ / 2) γᵀ Q γ)` with `Q` the Laplacian matrix of the path graph on
`Fin (M + 1)` (Gill et al. 2013, equation (14)), whose rows sum to zero
(`SimpleGraph.lapMatrix_mulVec_one_eq_zero`, `Q 1 = 0`);
`ProbabilityTheory.randomWalkPriorDensity_add_const` shows that it does not depend on the overall
level of `γ`, and `ProbabilityTheory.not_integrable_randomWalkPriorDensity` that it is improper
for `τ > 0`.
For shape `a > 0` and rate `b > 0`, the gamma prior has mean `a / b` and variance `a / b²`
(`ProbabilityTheory.integral_id_gammaMeasure`, `ProbabilityTheory.variance_id_gammaMeasure`), so
`1` and `1000` for the source's `a = b = 0.001`; `posterior_nonneg`: for such `a` and `b` the
posterior is nonnegative.

## Implementation notes

The cells are closed on the right, as in the definition above; Gill et al. write
`x_{k - 1} ≤ t < x_k`, which differs only at the grid points. For a nondecreasing grid with at least
one point, the first cell is the set of times `t ≤ x 0` (`cell_eq_iff`), which holds the times
`t ≤ 0` when the grid is positive. The likelihood is defined for any list of intervals, not only for
those of a genealogy (consecutive, with one lineage fewer after each coalescence). It vanishes when
an interval ending in a coalescence has fewer than two lineages
(`likelihood_eq_coalConstant_mul_exp`, as `C(n, 2) = 0` for `n < 2`); the concavity statements then
hold with Lean's `log 0 = 0`.

## References

* M. S. Gill, P. Lemey, N. R. Faria, A. Rambaut, B. Shapiro and M. A. Suchard, *Improving
  Bayesian population dynamics inference: a coalescent-based model for multiple loci*,
  Mol. Biol. Evol. 30 (2013), 713–724, doi:10.1093/molbev/mss265, Materials and Methods,
  equations (5)–(16) and (24).
* R. C. Griffiths and S. Tavaré, *Sampling theory for neutral alleles in a varying environment*,
  Philos. Trans. R. Soc. Lond. B 344 (1994), 403–410, doi:10.1098/rstb.1994.0079.
-/

@[expose] public section

open Real MeasureTheory Finset ProbabilityTheory

namespace Domains.Biology.PopulationGenetics.Coalescent.Skygrid

noncomputable section

-- An interval of a genealogy between two consecutive sampling or coalescent times, in time
-- backward from the most recent sample: its start and end, the number of lineages during it
-- and whether it ends in a coalescence. A genealogy is given by the list of its intervals.
structure LineageInterval where
  /-- The start of the interval. -/
  start : ℝ
  /-- The end of the interval. -/
  stop : ℝ
  /-- The number of lineages during the interval. -/
  lineages : ℕ
  /-- Whether the interval ends in a coalescence. -/
  coalescence : Bool

variable {M J : ℕ}

-- The grid cell of the time `t` for the grid points `x : Fin M → ℝ`: the number of grid points
-- `x i < t`, as an index of `Fin (M + 1)`.
def cell (x : Fin M → ℝ) (t : ℝ) : Fin (M + 1) :=
  ⟨(univ.filter fun i => x i < t).card,
    Nat.lt_succ_of_le ((card_filter_le _ _).trans_eq (card_fin M))⟩

-- The piecewise-constant effective population size `N_e(t) = exp (γ (cell x t))`.
def popSize (x : Fin M → ℝ) (γ : Fin (M + 1) → ℝ) (t : ℝ) : ℝ :=
  exp (γ (cell x t))

-- The length of the part of the interval `I` in the grid cell `k`: the Lebesgue measure of the
-- times `t` in `(I.start, I.stop]` with `cell x t = k`.
def cellLength (x : Fin M → ℝ) (I : LineageInterval) (k : Fin (M + 1)) : ℝ :=
  volume.real (Set.Ioc I.start I.stop ∩ cell x ⁻¹' {k})

-- Whether the part of the interval `I` in the grid cell `k` ends in a coalescence: `I` ends in
-- a coalescence and its end `I.stop` lies in the cell `k`.
def coalescesIn (x : Fin M → ℝ) (I : LineageInterval) (k : Fin (M + 1)) : Bool :=
  I.coalescence && decide (cell x I.stop = k)

-- The factor `(C(n, 2) / N) ^ δ * exp (-C(n, 2) Δ / N)` of a part of length `Δ` of an interval
-- with `n` lineages, on which the population size is `N`, ending in a coalescence (`δ = 1`) or
-- not (`δ = 0`).
def pieceFactor (n : ℕ) (δ : Bool) (Δ N : ℝ) : ℝ :=
  ((n.choose 2 : ℝ) / N) ^ δ.toNat * exp (-((n.choose 2 : ℝ) * Δ / N))

-- The likelihood of the interval `I`: the product of the factors of its parts in the grid cells.
def intervalLikelihood (x : Fin M → ℝ) (γ : Fin (M + 1) → ℝ) (I : LineageInterval) : ℝ :=
  ∏ k, pieceFactor I.lineages (coalescesIn x I k) (cellLength x I k) (exp (γ k))

-- The multilocus likelihood of the genealogies `g j` of the loci `j`: the product of the
-- likelihoods of their intervals.
def likelihood (x : Fin M → ℝ) (g : Fin J → List LineageInterval) (γ : Fin (M + 1) → ℝ) : ℝ :=
  ∏ j, ((g j).map (intervalLikelihood x γ)).prod

-- The number `c_k` of coalescences in the grid cell `k` over all loci.
def coalCount (x : Fin M → ℝ) (g : Fin J → List LineageInterval) (k : Fin (M + 1)) : ℕ :=
  ∑ j, (g j).countP fun I => coalescesIn x I k

-- The exposure `β_k`: the sum of `C(n, 2) Δ` over the parts of the intervals of all loci in the
-- grid cell `k`, `n` being the number of lineages and `Δ` the length of the part.
def exposure (x : Fin M → ℝ) (g : Fin J → List LineageInterval) (k : Fin (M + 1)) : ℝ :=
  ∑ j, ((g j).map fun I => (I.lineages.choose 2 : ℝ) * cellLength x I k).sum

-- The constant factor of the likelihood: the product of `C(n, 2)` over the intervals of all
-- loci that end in a coalescence, `n` being their number of lineages.
def coalConstant (g : Fin J → List LineageInterval) : ℝ :=
  ∏ j, ((g j).map fun I => if I.coalescence then (I.lineages.choose 2 : ℝ) else 1).prod

/-- **Skygrid multilocus coalescent model** (Gill et al. 2013). The grid points `x 0, …, x (M - 1)`
(the source's `x₁ < ⋯ < x_M`, the last being the cutoff) and the log population sizes
`γ : Fin (M + 1) → ℝ` give the effective population size `N_e(t) = exp (γ (cell x t))`
(`popSize`), where the cell `cell x t` of the time `t` is the number of grid points below `t`.
Each of the `J` loci has a genealogy `g j`, the list of its intervals between consecutive sampling
and coalescent times (`LineageInterval`). An interval with `n` lineages is split into its parts in
the cells: the part in the cell `k` has length `Δ` (`cellLength`) and the factor
`(C(n, 2) / exp (γ k)) ^ δ * exp (-C(n, 2) Δ / exp (γ k))` (`pieceFactor`), where `δ = 1` if the
interval ends in a coalescence and its end lies in the cell `k`, and `δ = 0` otherwise. The
likelihood `likelihood x g γ` is the product of these factors over the parts, the intervals and
the loci, and `posterior a b x g γ τ` is its product with the first-order random-walk prior
density `τ ^ (M / 2) * exp (-(τ / 2) * ∑_{k < M} (γ (k + 1) - γ k) ^ 2)` of `γ` with precision `τ`
(`ProbabilityTheory.randomWalkPriorDensity`) and with `ProbabilityTheory.gammaPDFReal a b τ`,
which for `a, b > 0` is the gamma density of `τ` with shape `a` and rate `b`. For such `a` and `b`,
Gill et al. (2013, equation (16)) take the posterior density of `(γ, τ)` given the genealogies to
be proportional to it. -/
def posterior (a b : ℝ) (x : Fin M → ℝ) (g : Fin J → List LineageInterval)
    (γ : Fin (M + 1) → ℝ) (τ : ℝ) : ℝ :=
  likelihood x g γ * randomWalkPriorDensity M τ γ * gammaPDFReal a b τ

/-! ### Grouping the likelihood by grid cell -/

-- The factor of a part with size `exp γ` as `C(n, 2) ^ δ * exp (-δ γ - C(n, 2) Δ exp (-γ))`.
private lemma pieceFactor_exp (n : ℕ) (δ : Bool) (Δ γ : ℝ) :
    pieceFactor n δ Δ (exp γ) = (n.choose 2 : ℝ) ^ δ.toNat *
      exp (-(δ.toNat * γ) - (n.choose 2 : ℝ) * Δ * exp (-γ)) := by
  unfold pieceFactor
  cases δ
  · simp only [Bool.toNat_false, pow_zero, one_mul, Nat.cast_zero, zero_mul, neg_zero, zero_sub]
    congr 1
    rw [exp_neg]
    field_simp
  · simp only [Bool.toNat_true, pow_one, Nat.cast_one, one_mul]
    rw [sub_eq_add_neg, exp_add, exp_neg γ]
    simp only [div_eq_mul_inv]
    ring

-- Exactly one grid cell holds the end of an interval: the indicators `coalescesIn x I k` sum
-- to that of `I.coalescence`.
private lemma sum_coalescesIn (x : Fin M → ℝ) (I : LineageInterval) :
    ∑ k, (coalescesIn x I k).toNat = I.coalescence.toNat := by
  unfold coalescesIn
  cases I.coalescence
  · simp
  · simp only [Bool.true_and, Bool.toNat_true]
    rw [sum_eq_single (cell x I.stop)]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · simp

-- The likelihood of one interval, grouped by grid cell.
private lemma intervalLikelihood_eq_mul_exp (x : Fin M → ℝ) (γ : Fin (M + 1) → ℝ)
    (I : LineageInterval) :
    intervalLikelihood x γ I =
      (if I.coalescence then (I.lineages.choose 2 : ℝ) else 1) *
        exp (∑ k, (-((coalescesIn x I k).toNat * γ k) -
          (I.lineages.choose 2 : ℝ) * cellLength x I k * exp (-γ k))) := by
  unfold intervalLikelihood
  simp only [pieceFactor_exp]
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, sum_coalescesIn, ← exp_sum]
  cases I.coalescence <;> simp

-- A product over a list of factors `a I * exp (f I)`.
private lemma list_prod_map_mul_exp {α : Type*} (l : List α) (a f : α → ℝ) :
    (l.map fun I => a I * exp (f I)).prod = (l.map a).prod * exp (l.map f).sum := by
  induction l with
  | nil => simp
  | cons I l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, exp_add]
    ring

-- A sum over a list of finite sums is the finite sum of the sums over the list.
private lemma list_sum_map_sum {α ι : Type*} [Fintype ι] (l : List α) (f : α → ι → ℝ) :
    (l.map fun I => ∑ k, f I k).sum = ∑ k, (l.map fun I => f I k).sum := by
  induction l with
  | nil => simp
  | cons I l ih =>
    simp only [List.map_cons, List.sum_cons, ih, sum_add_distrib]

-- A sum over a list of terms `-(u I * γ) - v I * e`.
private lemma list_sum_map_neg_mul_sub {α : Type*} (l : List α) (u v : α → ℝ) (γ e : ℝ) :
    (l.map fun I => -(u I * γ) - v I * e).sum = -((l.map u).sum * γ) - (l.map v).sum * e := by
  induction l with
  | nil => simp
  | cons I l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

-- The number of elements of a list satisfying `p`, as a sum of indicators.
private lemma countP_eq_sum {α : Type*} (l : List α) (p : α → Bool) :
    ((l.countP p : ℕ) : ℝ) = (l.map fun I => ((p I).toNat : ℝ)).sum := by
  induction l with
  | nil => simp
  | cons I l ih =>
    rw [List.countP_cons, List.map_cons, List.sum_cons, Nat.cast_add, ih]
    cases p I <;> simp [add_comm]

/-- **Grouping the skygrid likelihood by grid cell**:
`likelihood x g γ = coalConstant g * exp (∑_k (-(c_k γ_k) - β_k exp (-γ_k)))`. Here the cell of a
time `t` is the number of grid points `x i < t`; `likelihood x g γ` is the multilocus likelihood,
the product, over the loci `j`, the intervals `I` of the genealogy `g j` and the grid cells `l`, of
the factors `(C(n, 2) / exp (γ l)) ^ δ * exp (-C(n, 2) Δ / exp (γ l))`, where `n` is the number of
lineages of `I`, `Δ` the length of the part of `(I.start, I.stop]` in the cell `l`, and `δ = 1` if
`I` ends in a coalescence and `I.stop` lies in the cell `l`, `δ = 0` otherwise;
`c_k = coalCount x g k` is the number of intervals `I` of all loci that end in a coalescence and
whose end `I.stop` lies in the cell `k`; `β_k = exposure x g k` is the sum, over the intervals `I`
of all loci, of `C(n, 2)` times the length of the part of `(I.start, I.stop]` in the cell `k`, `n`
being the number of lineages of `I`; and `coalConstant g` is the product of `C(n, 2)` over the
intervals of all loci that end in a coalescence, `n` being their number of lineages. -/
theorem likelihood_eq_coalConstant_mul_exp (x : Fin M → ℝ) (g : Fin J → List LineageInterval)
    (γ : Fin (M + 1) → ℝ) :
    likelihood x g γ = coalConstant g *
      exp (∑ k, (-((coalCount x g k : ℝ) * γ k) - exposure x g k * exp (-γ k))) := by
  have hI : intervalLikelihood x γ = fun I =>
      (if I.coalescence then (I.lineages.choose 2 : ℝ) else 1) *
        exp (∑ k, (-((coalescesIn x I k).toNat * γ k) -
          (I.lineages.choose 2 : ℝ) * cellLength x I k * exp (-γ k))) :=
    funext (intervalLikelihood_eq_mul_exp x γ)
  unfold likelihood coalConstant
  rw [hI]
  simp only [list_prod_map_mul_exp, prod_mul_distrib, ← exp_sum, list_sum_map_sum]
  congr 2
  rw [Finset.sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp only [list_sum_map_neg_mul_sub, sum_sub_distrib, sum_neg_distrib, ← sum_mul]
  unfold coalCount exposure
  push_cast
  simp only [countP_eq_sum]


/-- **The exposures are nonnegative**: `0 ≤ exposure x g k` for every grid cell `k`, where the
exposure `exposure x g k` is the sum of `C(n, 2) Δ` over the intervals `I` of all loci, `n` being
the number of lineages of `I` and `Δ` the length of the part of `(I.start, I.stop]` in the cell `k`;
the cell of a time `t` is the number of grid points `x i < t`. -/
lemma exposure_nonneg (x : Fin M → ℝ) (g : Fin J → List LineageInterval) (k : Fin (M + 1)) :
    0 ≤ exposure x g k := by
  unfold exposure
  refine sum_nonneg fun j _ => List.sum_nonneg fun y hy => ?_
  obtain ⟨I, -, rfl⟩ := List.mem_map.mp hy
  exact mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg

/-- The constant factor `coalConstant g` of the likelihood is nonnegative. Here `coalConstant g` is
the product of `C(n, 2)` over the intervals of all loci that end in a coalescence, `n` being their
number of lineages. -/
lemma coalConstant_nonneg (g : Fin J → List LineageInterval) : 0 ≤ coalConstant g := by
  unfold coalConstant
  refine prod_nonneg fun j _ => List.prod_nonneg fun y hy => ?_
  obtain ⟨I, -, rfl⟩ := List.mem_map.mp hy
  split_ifs <;> positivity

/-- The constant factor `coalConstant g` of the likelihood is positive when every interval that ends
in a coalescence has at least two lineages. Here `coalConstant g` is the product of `C(n, 2)` over
the intervals of all loci that end in a coalescence, `n` being their number of lineages. -/
lemma coalConstant_pos {g : Fin J → List LineageInterval}
    (hg : ∀ j, ∀ I ∈ g j, I.coalescence = true → 2 ≤ I.lineages) : 0 < coalConstant g := by
  unfold coalConstant
  refine prod_pos fun j _ => List.prod_pos fun y hy => ?_
  obtain ⟨I, hI, rfl⟩ := List.mem_map.mp hy
  split_ifs with h
  · exact_mod_cast Nat.choose_pos (hg j I hI h)
  · exact one_pos

/-- **The skygrid posterior is nonnegative** for a positive shape `a` and rate `b`:
`0 ≤ posterior a b x g γ τ` for every precision `τ`. -/
lemma posterior_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : Fin M → ℝ)
    (g : Fin J → List LineageInterval) (γ : Fin (M + 1) → ℝ) (τ : ℝ) :
    0 ≤ posterior a b x g γ τ := by
  have hlik : 0 ≤ likelihood x g γ := by
    rw [likelihood_eq_coalConstant_mul_exp]
    exact mul_nonneg (coalConstant_nonneg g) (exp_pos _).le
  -- For `τ ≥ 0` each factor is nonnegative; for `τ < 0` the gamma factor is `0`.
  rcases le_or_gt 0 τ with hτ | hτ
  · exact mul_nonneg (mul_nonneg hlik (randomWalkPriorDensity_nonneg hτ γ))
      (gammaPDFReal_nonneg ha hb τ)
  · have h0 : gammaPDFReal a b τ = 0 := by simp [gammaPDFReal, not_le.mpr hτ]
    rw [posterior, h0, mul_zero]

/-! ### Concavity of the log-likelihood -/

-- Moving one log size: the log-likelihood as an affine function of `t` plus
-- `-(c_k t) - β_k exp (-t)`, when the constant factor is nonzero.
private lemma log_likelihood_update (x : Fin M → ℝ) (g : Fin J → List LineageInterval)
    (γ : Fin (M + 1) → ℝ) (k : Fin (M + 1)) (hC : coalConstant g ≠ 0) (t : ℝ) :
    log (likelihood x g (Function.update γ k t)) =
      (log (coalConstant g) + ∑ k' ∈ univ.erase k,
          (-((coalCount x g k' : ℝ) * γ k') - exposure x g k' * exp (-γ k'))) +
        (-((coalCount x g k : ℝ) * t) - exposure x g k * exp (-t)) := by
  rw [likelihood_eq_coalConstant_mul_exp, log_mul hC (exp_pos _).ne', log_exp,
    ← add_sum_erase _ _ (mem_univ k), Function.update_self]
  have : ∀ k' ∈ univ.erase k, (-((coalCount x g k' : ℝ) * Function.update γ k t k') -
      exposure x g k' * exp (-Function.update γ k t k')) =
        -((coalCount x g k' : ℝ) * γ k') - exposure x g k' * exp (-γ k') := by
    intro k' hk'
    rw [Function.update_of_ne (ne_of_mem_erase hk')]
  rw [sum_congr rfl this]
  ring

-- `t ↦ A + (-(c t) - β exp (-t))` is concave for `β ≥ 0`.
private lemma concaveOn_add_neg_mul_sub_mul_exp_neg (A c β : ℝ) (hβ : 0 ≤ β) :
    ConcaveOn ℝ Set.univ fun t => A + (-(c * t) - β * exp (-t)) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
  have hconv := convexOn_exp.2 (Set.mem_univ (-u)) (Set.mem_univ (-v)) ha hb hab
  simp only [smul_eq_mul] at hconv ⊢
  have hneg : -(a * u + b * v) = a * -u + b * -v := by ring
  rw [hneg]
  have hmul := mul_le_mul_of_nonneg_left hconv hβ
  have hA : A = a * A + b * A := by rw [← add_mul, hab, one_mul]
  nlinarith

/-- **Concavity of the skygrid log-likelihood in each log population size**: for every grid cell
`k`, the log-likelihood `t ↦ log (likelihood x g (Function.update γ k t))`, with the other log sizes
fixed, is concave on `ℝ`. Here the cell of a time `t` is the number of grid points `x i < t`, and
`likelihood x g γ` is the multilocus likelihood, the product, over the loci `j`, the intervals `I`
of the genealogy `g j` and the grid cells `l`, of the factors
`(C(n, 2) / exp (γ l)) ^ δ * exp (-C(n, 2) Δ / exp (γ l))`, where `n` is the number of lineages of
`I`, `Δ` the length of the part of `(I.start, I.stop]` in the cell `l`, and `δ = 1` if `I` ends in a
coalescence and `I.stop` lies in the cell `l`, `δ = 0` otherwise. -/
theorem concaveOn_log_likelihood_update (x : Fin M → ℝ) (g : Fin J → List LineageInterval)
    (γ : Fin (M + 1) → ℝ) (k : Fin (M + 1)) :
    ConcaveOn ℝ Set.univ fun t => log (likelihood x g (Function.update γ k t)) := by
  by_cases hC : coalConstant g = 0
  · have h0 : ∀ γ', likelihood x g γ' = 0 := fun γ' => by
      rw [likelihood_eq_coalConstant_mul_exp, hC, zero_mul]
    simp only [h0, log_zero]
    exact concaveOn_const 0 convex_univ
  · simp only [log_likelihood_update x g γ k hC]
    exact concaveOn_add_neg_mul_sub_mul_exp_neg _ _ _ (exposure_nonneg x g k)

/-- **The skygrid log-likelihood, grouped by grid cell**: if `coalConstant g ≠ 0`, then
`log (likelihood x g γ) = log (coalConstant g) + ∑_k (-(c_k γ_k) - β_k exp (-γ_k))`. Here the cell
of a time `t` is the number of grid points `x i < t`; `likelihood x g γ` is the multilocus
likelihood, the product, over the loci `j`, the intervals `I` of the genealogy `g j` and the grid
cells `l`, of the factors `(C(n, 2) / exp (γ l)) ^ δ * exp (-C(n, 2) Δ / exp (γ l))`, where `n` is
the number of lineages of `I`, `Δ` the length of the part of `(I.start, I.stop]` in the cell `l`,
and `δ = 1` if `I` ends in a coalescence and `I.stop` lies in the cell `l`, `δ = 0` otherwise;
`c_k = coalCount x g k` is the number of intervals `I` of all loci that end in a coalescence and
whose end `I.stop` lies in the cell `k`; `β_k = exposure x g k` is the sum, over the intervals `I`
of all loci, of `C(n, 2)` times the length of the part of `(I.start, I.stop]` in the cell `k`, `n`
being the number of lineages of `I`; and `coalConstant g` is the product of `C(n, 2)` over the
intervals of all loci that end in a coalescence, `n` being their number of lineages. -/
lemma log_likelihood_eq_add_sum (x : Fin M → ℝ) (g : Fin J → List LineageInterval)
    (γ : Fin (M + 1) → ℝ) (hC : coalConstant g ≠ 0) :
    log (likelihood x g γ) = log (coalConstant g) +
      ∑ k, (-((coalCount x g k : ℝ) * γ k) - exposure x g k * exp (-γ k)) := by
  rw [likelihood_eq_coalConstant_mul_exp, log_mul hC (exp_pos _).ne', log_exp]

/-- **Joint concavity of the skygrid log-likelihood**: `γ ↦ log (likelihood x g γ)` is concave on
`Fin (M + 1) → ℝ`. Here the cell of a time `t` is the number of grid points `x i < t`, and
`likelihood x g γ` is the multilocus likelihood, the product, over the loci `j`, the intervals `I`
of the genealogy `g j` and the grid cells `l`, of the factors
`(C(n, 2) / exp (γ l)) ^ δ * exp (-C(n, 2) Δ / exp (γ l))`, where `n` is the number of lineages of
`I`, `Δ` the length of the part of `(I.start, I.stop]` in the cell `l`, and `δ = 1` if `I` ends in a
coalescence and `I.stop` lies in the cell `l`, `δ = 0` otherwise. -/
theorem concaveOn_log_likelihood (x : Fin M → ℝ) (g : Fin J → List LineageInterval) :
    ConcaveOn ℝ Set.univ fun γ => log (likelihood x g γ) := by
  by_cases hC : coalConstant g = 0
  · have h0 : ∀ γ', likelihood x g γ' = 0 := fun γ' => by
      rw [likelihood_eq_coalConstant_mul_exp, hC, zero_mul]
    simp only [h0, log_zero]
    exact concaveOn_const 0 convex_univ
  · simp only [log_likelihood_eq_add_sum x g _ hC]
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply]
    have hterm : ∀ k : Fin (M + 1),
        a * (-((coalCount x g k : ℝ) * u k) - exposure x g k * exp (-u k)) +
          b * (-((coalCount x g k : ℝ) * v k) - exposure x g k * exp (-v k)) ≤
        -((coalCount x g k : ℝ) * (a * u k + b * v k)) -
          exposure x g k * exp (-(a * u k + b * v k)) := by
      intro k
      have h := (concaveOn_add_neg_mul_sub_mul_exp_neg 0 (coalCount x g k : ℝ)
        (exposure x g k) (exposure_nonneg x g k)).2 (Set.mem_univ (u k)) (Set.mem_univ (v k))
          ha hb hab
      simp only [smul_eq_mul, zero_add] at h
      exact h
    have hsum := sum_le_sum fun k (_ : k ∈ univ) => hterm k
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
    have hA : log (coalConstant g) = a * log (coalConstant g) + b * log (coalConstant g) := by
      rw [← add_mul, hab, one_mul]
    nlinarith

-- The derivative of `t ↦ A + (-(c t) - β exp (-t))`.
private lemma hasDerivAt_add_neg_mul_sub_mul_exp_neg (A c β t : ℝ) :
    HasDerivAt (fun t => A + (-(c * t) - β * exp (-t))) (-c + β * exp (-t)) t := by
  have h1 : HasDerivAt (fun t => exp (-t)) (-exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  have h2 : HasDerivAt (fun t => A + (-(c * t) - β * exp (-t)))
      (0 + (-(c * 1) - β * -exp (-t))) t :=
    (hasDerivAt_const t A).add (((hasDerivAt_id' t).const_mul c).neg.sub (h1.const_mul β))
  convert h2 using 1
  ring

-- The derivative of `t ↦ -c + β exp (-t)`.
private lemma hasDerivAt_neg_add_mul_exp_neg (c β t : ℝ) :
    HasDerivAt (fun t => -c + β * exp (-t)) (-(β * exp (-t))) t := by
  have h1 : HasDerivAt (fun t => exp (-t)) (-exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  have h2 : HasDerivAt (fun t => -c + β * exp (-t)) (0 + β * -exp (-t)) t :=
    (hasDerivAt_const t (-c)).add (h1.const_mul β)
  convert h2 using 1
  ring

/-- **Second derivative of the skygrid log-likelihood in one log population size**: if every
interval that ends in a coalescence has at least two lineages, then for every grid cell `k` the
second derivative of `t ↦ log (likelihood x g (Function.update γ k t))` at `t` is `-(β_k exp (-t))`.
Here the cell of a time `t` is the number of grid points `x i < t`; `likelihood x g γ` is the
multilocus likelihood, the product, over the loci `j`, the intervals `I` of the genealogy `g j` and
the grid cells `l`, of the factors `(C(n, 2) / exp (γ l)) ^ δ * exp (-C(n, 2) Δ / exp (γ l))`, where
`n` is the number of lineages of `I`, `Δ` the length of the part of `(I.start, I.stop]` in the cell
`l`, and `δ = 1` if `I` ends in a coalescence and `I.stop` lies in the cell `l`, `δ = 0` otherwise;
and `β_k = exposure x g k` is the sum, over the intervals `I` of all loci, of `C(n, 2)` times the
length of the part of `(I.start, I.stop]` in the cell `k`, `n` being the number of lineages of `I`.
-/
theorem deriv_deriv_log_likelihood_update (x : Fin M → ℝ) {g : Fin J → List LineageInterval}
    (hg : ∀ j, ∀ I ∈ g j, I.coalescence = true → 2 ≤ I.lineages) (γ : Fin (M + 1) → ℝ)
    (k : Fin (M + 1)) (t : ℝ) :
    deriv (deriv fun t => log (likelihood x g (Function.update γ k t))) t =
      -(exposure x g k * exp (-t)) := by
  have hC := (coalConstant_pos hg).ne'
  simp only [log_likelihood_update x g γ k hC]
  have hd : deriv (fun t => (log (coalConstant g) + ∑ k' ∈ univ.erase k,
      (-((coalCount x g k' : ℝ) * γ k') - exposure x g k' * exp (-γ k'))) +
        (-((coalCount x g k : ℝ) * t) - exposure x g k * exp (-t))) =
      fun t => -(coalCount x g k : ℝ) + exposure x g k * exp (-t) :=
    funext fun t => (hasDerivAt_add_neg_mul_sub_mul_exp_neg _ _ _ t).deriv
  rw [hd]
  exact (hasDerivAt_neg_add_mul_exp_neg _ _ t).deriv

/-! ### Grid cells -/

-- If the grid points `x i` with `i < k` are below `t` and those with `i ≥ k` are at least `t`,
-- then `t` lies in the cell `k`, whatever the order of the grid points.
private lemma cell_eq_of_forall {x : Fin M → ℝ} {t : ℝ} {k : Fin (M + 1)}
    (h1 : ∀ i : Fin M, (i : ℕ) < k → x i < t) (h2 : ∀ i : Fin M, (k : ℕ) ≤ i → t ≤ x i) :
    cell x t = k := by
  have hset : (univ.filter fun i => x i < t) = univ.filter fun i : Fin M => (i : ℕ) < k := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun h => ?_, h1 i⟩
    by_contra h'
    rw [not_lt] at h'
    exact absurd (h2 i h') (not_le.mpr h)
  apply Fin.ext
  change (univ.filter fun i => x i < t).card = k
  rw [hset, Fin.card_filter_val_lt]
  have := k.isLt
  omega

-- For a nondecreasing grid, the cell `k` is where the grid points `x i` with `i < k` are below
-- `t` and those with `i ≥ k` are at least `t`.
private lemma cell_eq_iff_forall {x : Fin M → ℝ} (hx : Monotone x) {t : ℝ} {k : Fin (M + 1)} :
    cell x t = k ↔
      (∀ i : Fin M, (i : ℕ) < k → x i < t) ∧ ∀ i : Fin M, (k : ℕ) ≤ i → t ≤ x i := by
  refine ⟨fun h => ?_, fun h => cell_eq_of_forall h.1 h.2⟩
  have hk : (univ.filter fun i => x i < t).card = k := by
    rw [← h]
    rfl
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · by_contra hlt
    rw [not_lt] at hlt
    have hsub : (univ.filter fun j => x j < t) ⊆ univ.filter fun j : Fin M => (j : ℕ) < i := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      by_contra hji
      rw [not_lt] at hji
      exact absurd ((hx (Fin.le_iff_val_le_val.mpr hji)).trans_lt hj) (not_lt.mpr hlt)
    have hle := card_le_card hsub
    rw [hk, Fin.card_filter_val_lt] at hle
    omega
  · by_contra hlt
    rw [not_le] at hlt
    have hsub : (univ.filter fun j : Fin M => (j : ℕ) < i + 1) ⊆ univ.filter fun j => x j < t := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      exact (hx (Fin.le_iff_val_le_val.mpr (by omega))).trans_lt hlt
    have hle := card_le_card hsub
    rw [hk, Fin.card_filter_val_lt] at hle
    have := i.isLt
    omega

/-- **Grid cells of a nondecreasing grid**: the cell `cell x t` of the time `t` is the number of
grid points `x i < t`. If the grid points `x 0 ≤ ⋯ ≤ x (M - 1)` are nondecreasing, the time `t` lies
in the cell `k` exactly when the grid point `x (k - 1)` before the cell is below `t` (for `k > 0`)
and the grid point `x k` is at least `t` (for `k < M`). So, for `M ≥ 1`, the cell `0` is `t ≤ x 0`,
the cell `k` with `0 < k < M` is `x (k - 1) < t ≤ x k`, and the cell `M` is `t > x (M - 1)`; for
`M = 0`, every time lies in the cell `0`. -/
theorem cell_eq_iff {x : Fin M → ℝ} (hx : Monotone x) {t : ℝ} {k : Fin (M + 1)} :
    cell x t = k ↔
      (∀ i : Fin M, (i : ℕ) + 1 = k → x i < t) ∧ ∀ i : Fin M, (i : ℕ) = k → t ≤ x i := by
  rw [cell_eq_iff_forall hx]
  refine ⟨fun h => ⟨fun i hi => h.1 i (by omega), fun i hi => h.2 i hi.ge⟩, fun h => ⟨?_, ?_⟩⟩
  · intro i hi
    have hk : (k : ℕ) - 1 < M := by
      have := i.isLt
      omega
    exact (hx (Fin.le_iff_val_le_val.mpr (show (i : ℕ) ≤ (k : ℕ) - 1 by omega))).trans_lt
      (h.1 ⟨(k : ℕ) - 1, hk⟩ (by simp only; omega))
  · intro i hi
    have hk : (k : ℕ) < M := lt_of_le_of_lt hi i.isLt
    exact (h.2 ⟨k, hk⟩ rfl).trans (hx (Fin.le_iff_val_le_val.mpr hi))

/-- The grid cell `cell x t` of the time `t`, the number of grid points `x i < t`, is a measurable
function of `t`. -/
lemma measurable_cell (x : Fin M → ℝ) : Measurable (cell x) := by
  refine measurable_to_countable' fun k => ?_
  have hset : cell x ⁻¹' {k} =
      (fun t => ∑ i, if x i < t then (1 : ℕ) else 0) ⁻¹' {(k : ℕ)} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Fin.ext_iff]
    rw [← card_filter]
    rfl
  rw [hset]
  exact (Finset.measurable_sum _ fun i _ =>
    Measurable.ite measurableSet_Ioi measurable_const measurable_const) (measurableSet_singleton _)

/-- **The parts of an interval add up to it**: for any grid, the lengths of the parts of the
interval `(I.start, I.stop]` in the grid cells sum to `max (I.stop - I.start) 0`. Here the part in
the cell `k` is the set of times `t` in `(I.start, I.stop]` whose cell is `k`, and the cell of a
time `t` is the number of grid points `x i < t`. -/
lemma sum_cellLength (x : Fin M → ℝ) (I : LineageInterval) :
    ∑ k, cellLength x I k = max (I.stop - I.start) 0 := by
  unfold cellLength
  have hd : (↑(univ : Finset (Fin (M + 1))) : Set (Fin (M + 1))).PairwiseDisjoint
      fun k => Set.Ioc I.start I.stop ∩ cell x ⁻¹' {k} := by
    intro k _ k' _ hkk'
    exact Set.disjoint_left.mpr fun t ht ht' => hkk' (ht.2.symm.trans ht'.2)
  have hm : ∀ k ∈ (univ : Finset (Fin (M + 1))),
      MeasurableSet (Set.Ioc I.start I.stop ∩ cell x ⁻¹' {k}) := fun k _ =>
    measurableSet_Ioc.inter (measurable_cell x (measurableSet_singleton _))
  have hfin : ∀ k ∈ (univ : Finset (Fin (M + 1))),
      volume (Set.Ioc I.start I.stop ∩ cell x ⁻¹' {k}) ≠ ⊤ := fun k _ =>
    ((measure_mono Set.inter_subset_left).trans_lt measure_Ioc_lt_top).ne
  rw [← measureReal_biUnion_finset hd hm hfin]
  have hU : (⋃ k ∈ (univ : Finset (Fin (M + 1))), Set.Ioc I.start I.stop ∩ cell x ⁻¹' {k}) =
      Set.Ioc I.start I.stop := by
    ext t
    simp
  rw [hU, Real.volume_real_Ioc]

/-! ### The variable-size coalescent form -/

/-- **The skygrid factor of an interval in the variable-size coalescent form**: for an interval `I`
with `I.start ≤ I.stop` and `n` lineages, the product `intervalLikelihood x γ I`, over the grid
cells `k`, of the factors `(C(n, 2) / exp (γ k)) ^ δ_k * exp (-C(n, 2) Δ_k / exp (γ k))` is
`(C(n, 2) / N_e(I.stop)) ^ δ * exp (-C(n, 2) ∫_{I.start}^{I.stop} dt / N_e(t))`. Here the cell of a
time `t` is the number of grid points `x i < t`; `Δ_k` is the length of the part of
`(I.start, I.stop]` in the cell `k`; `δ_k = 1` if `I` ends in a coalescence and `I.stop` lies in the
cell `k`, `δ_k = 0` otherwise; `N_e(t) = popSize x γ t = exp (γ (cell x t))`; and `δ` is `1` if `I`
ends in a coalescence and `0` otherwise. -/
theorem intervalLikelihood_eq_integral (x : Fin M → ℝ) (γ : Fin (M + 1) → ℝ)
    {I : LineageInterval} (hI : I.start ≤ I.stop) :
    intervalLikelihood x γ I =
      ((I.lineages.choose 2 : ℝ) / popSize x γ I.stop) ^ I.coalescence.toNat *
        exp (-((I.lineages.choose 2 : ℝ) * ∫ t in I.start..I.stop, (popSize x γ t)⁻¹)) := by
  unfold intervalLikelihood pieceFactor
  rw [prod_mul_distrib, ← exp_sum]
  congr 1
  · unfold coalescesIn popSize
    cases I.coalescence
    · simp
    · simp only [Bool.true_and, Bool.toNat_true, pow_one]
      rw [prod_eq_single (cell x I.stop)]
      · simp
      · intro k _ hk
        simp [Ne.symm hk]
      · simp
  · congr 1
    rw [intervalIntegral.integral_of_le hI]
    have hpt : ∀ t, (popSize x γ t)⁻¹ =
        ∑ k, (cell x ⁻¹' {k}).indicator (fun _ => (exp (γ k))⁻¹) t := by
      intro t
      rw [sum_eq_single (cell x t)]
      · rw [Set.indicator_of_mem (by simp), popSize]
      · intro k _ hk
        exact Set.indicator_of_notMem (by simpa using Ne.symm hk) _
      · simp
    simp_rw [hpt]
    rw [integral_finsetSum]
    · simp_rw [setIntegral_indicator (measurable_cell x (measurableSet_singleton _)),
        setIntegral_const, smul_eq_mul, mul_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun k _ => ?_
      unfold cellLength
      ring
    · intro k _
      exact (integrableOn_const (measure_Ioc_lt_top).ne).indicator
        (measurable_cell x (measurableSet_singleton _))

end

end Domains.Biology.PopulationGenetics.Coalescent.Skygrid
