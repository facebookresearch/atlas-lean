/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Semigroup
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import MathlibExt.Analysis.ODE.ConstantInputRelaxation
import MathlibExt.Analysis.ODE.LinearSystemFundamentalMatrix
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Binding-site partnership network and its stationary degree distribution

The partnership network of Leung, Kretzschmar and Diekmann. Every individual has partnership
capacity `n ≥ 1`: `n` binding sites, each free or occupied by a partner. Individuals are born with
no partner and die at per-capita rate `μ`; births balance deaths, so ages are exponentially
distributed with density `μ e^{-μ a}`. Binding sites behave independently: an occupied site
becomes free at rate `σ + μ` (separation, or death of the partner), and a free site becomes
occupied at rate `ρ F`, where `F` is the fraction of free binding sites in the population. So an
individual with `k` partners moves to `k + 1` partners at rate `ρ F (n - k)` and to `k - 1` at
rate `(σ + μ) k`.

## Main definitions

* `partnerRate n ρ σ μ F`: the matrix of these rates for the number of partners of one
  individual, at free-site fraction `F`. For `n = 1` it is the free/occupied chain of one
  binding site.
* `populationField n ρ σ μ x`: the right-hand side of the balance equations
  `x' = μ (e₀ - x) + x ᵥ* partnerRate n ρ σ μ F` for the fractions `x k` of individuals with `k`
  partners, where `e₀ = Pi.single 0 1` and `F = freeSiteFraction n x = (∑ k, (n - k) x k) / n`.
* `stationaryFreeSiteFraction`, `siteOccupancy`, `stationaryDegreeDist`, `newPartnerDegreeDist`
  and `partnershipEndDegreeDist`: the quantities `F̄`, `ε(a)`, `P_k`, `q_k` and `Q_k`.

## Main result

* `stationary_degree_distribution`: for `n ≥ 1`, `ρ > 0`, `σ ≥ 0` and `μ > 0`, along every
  solution of the balance equations on `[0, ∞)` whose fractions sum to `1` at time `0`, the
  free-site fraction solves `F' = μ + (σ + μ)(1 - F) - ρ F² - μ F`, and it tends to `F̄` when the
  initial fractions are moreover nonnegative. With the free-site fraction held at `F̄`, a binding
  site that is free at age `0` is occupied at age `a` with probability `ε(a)`; an individual with
  no partner at age `0` has `k` partners at age `a` with the binomial probability
  `C(n, k) ε(a)^k (1 - ε(a))^(n - k)`; averaging over the exponential age density gives `P_k`,
  which is the only stationary probability vector of the balance equations; and `q` and `Q` are
  probability vectors with the closed forms `(n - k + 1) P_{k - 1} / (n F̄)` and
  `k P_k / (n (1 - F̄))`.

## Implementation notes

* The rates do not depend on age, so the fractions `x k` obey the balance equations whatever the
  age structure of the population: they are the age-structured description summed over ages.
  The free-site fraction obeys a closed equation because the rates are linear in `k`; the
  fractions keep summing to `1` because births balance deaths.
* The limit of `F` follows by comparison (`F` stays nonnegative) and from the decrease of
  `(F - F̄)² e^{2 (σ + 2μ + ρ F̄) t}`.
* `ε` is the constant-input relaxation `amount` of
  `MathlibExt.Analysis.ODE.ConstantInputRelaxation`.
  The binomial weights at `ε(a)` solve the forward equation of `partnerRate`, so they are the
  first row of `ProbabilityTheory.ctmcTransition`, by the uniqueness in
  `ODE.existsUnique_hasDerivAt_eq_continuousLinearMap`; their mean comes from
  `bernsteinPolynomial.sum_smul`.
* `P` is an equilibrium of the balance equations by the fundamental theorem of calculus on
  `(0, ∞)`, and the only one with free-site fraction `F̄` because `partnerRate - μ • 1` is
  strictly diagonally dominant (`det_ne_zero_of_sum_row_lt_diag`).

## References

* K. Y. Leung, M. Kretzschmar and O. Diekmann, *SI infection on a dynamic partnership network:
  characterization of R₀*, Journal of Mathematical Biology 71(1) (2015) 1–56, Section 2,
  <https://doi.org/10.1007/s00285-014-0808-5>, PMCID PMC4430681.
-/

open Finset Filter Topology MeasureTheory ProbabilityTheory Matrix Set Real

namespace Domains.Biology.Epidemiology.BindingSitePartnershipNetwork

@[expose] public section

/-- **Partner-count rate matrix of the binding-site partnership network.** For a capacity `n`,
reals `ρ`, `σ`, `μ` and a free-site fraction `F`, `partnerRate n ρ σ μ F` is the square matrix
indexed by the numbers of partners `0, …, n` whose entry `(i, j)` is `ρ F (n - i)` if
`j = i + 1`, `(σ + μ) i` if `i = j + 1`, `-(ρ F (n - i) + (σ + μ) i)` if `j = i`, and `0`
otherwise. In the model, where `ρ`, `F`, `σ` and `μ` are nonnegative, the entry `(i, j)` with
`j ≠ i` is the rate at which an individual with `i` partners moves to `j` partners (the convention
of `ProbabilityTheory.IsRateMatrix`): each of its `n - i` free binding sites becomes occupied at
rate `ρ F`, and each of its `i` occupied sites becomes free at rate `σ + μ`, by separation or by
the death of the partner.

Source: K. Y. Leung, M. Kretzschmar and O. Diekmann, *SI infection on a dynamic partnership
network: characterization of R₀*, J. Math. Biol. 71(1) (2015) 1–56, Section 2: the transitions
`k → k + 1` at rate `ρ (n - k) F` and `k → k - 1` at rate `(σ + μ) k`. Their matrix `A(F)` there
has the rate from `j` to `i` in entry `(i, j)`, so it is the transpose of this one. -/
def partnerRate (n : ℕ) (ρ σ μ F : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j =>
    if (j : ℕ) = i + 1 then ρ * F * ((n : ℝ) - (i : ℕ))
    else if (i : ℕ) = j + 1 then (σ + μ) * (i : ℕ)
    else if (i : ℕ) = j then -(ρ * F * ((n : ℝ) - (i : ℕ)) + (σ + μ) * (i : ℕ))
    else 0

-- The fraction of free binding sites, `F = (∑ k, (n - k) x k) / n`, of a population in which a
-- fraction `x k` of the individuals has `k` partners (Leung, Kretzschmar and Diekmann 2015,
-- Eq. (3)); `x / 0 = 0`, so it is `0` when `n = 0`.
noncomputable def freeSiteFraction (n : ℕ) (x : Fin (n + 1) → ℝ) : ℝ :=
  (∑ k : Fin (n + 1), ((n : ℝ) - ((k : ℕ) : ℝ)) * x k) / n

/-- **Population balance of the binding-site partnership network.** For a capacity `n`, reals
`ρ`, `σ`, `μ` and a vector `x : Fin (n + 1) → ℝ`, read as the fractions `x k` of the individuals
with `k` partners, `populationField n ρ σ μ x` is the vector
`μ • (Pi.single 0 1 - x) + x ᵥ* partnerRate n ρ σ μ F`, where `F = (∑ k, (n - k) x k) / n`
(`freeSiteFraction`, with `x / 0 = 0`) is the fraction of free binding sites. The balance
equations `x' = populationField n ρ σ μ x` describe a large population in which individuals are
born with no partner at per-capita rate `μ`, die at per-capita rate `μ`, and change their number
of partners at the rates `partnerRate n ρ σ μ F`.

Source: K. Y. Leung, M. Kretzschmar and O. Diekmann, *SI infection on a dynamic partnership
network: characterization of R₀*, J. Math. Biol. 71(1) (2015) 1–56, Section 2: newborns with no
partner, death at per-capita rate `μ`, the transition rates, and Eq. (3) for the free-site
fraction. Section 3.4 writes the network with infection as such balance equations (Eq. (18));
writing the network without infection this way is original to this formalization. -/
noncomputable def populationField (n : ℕ) (ρ σ μ : ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  μ • (Pi.single 0 1 - x) + x ᵥ* partnerRate n ρ σ μ (freeSiteFraction n x)

-- The free-site fraction `F̄ = (√((σ + 2μ)(4ρ + σ + 2μ)) - (σ + 2μ)) / (2ρ)` (Leung, Kretzschmar
-- and Diekmann 2015, Eq. (5)); `√` of a negative number is `0` and `x / 0 = 0`.
noncomputable def stationaryFreeSiteFraction (ρ σ μ : ℝ) : ℝ :=
  (√((σ + 2 * μ) * (4 * ρ + σ + 2 * μ)) - (σ + 2 * μ)) / (2 * ρ)

-- The occupancy `ε(a) = ρF / (ρF + σ + μ) · (1 - e^{-(ρF + σ + μ) a})` at age `a` for a
-- free-site fraction `F` (Leung, Kretzschmar and Diekmann 2015, Section 2, with `F = F̄`);
-- `x / 0 = 0`.
noncomputable def siteOccupancy (ρ σ μ F a : ℝ) : ℝ :=
  ρ * F / (ρ * F + σ + μ) * (1 - exp (-(ρ * F + σ + μ) * a))

-- `P_k = C(n, k) ∫₀^∞ μ e^{-μ a} ε(a)^k (1 - ε(a))^(n - k) da`, with `ε` at `F̄`; it is `0` for
-- `k > n`, and the integral of a non-integrable function is `0`.
noncomputable def stationaryDegreeDist (n : ℕ) (ρ σ μ : ℝ) (k : ℕ) : ℝ :=
  (n.choose k : ℝ) * ∫ a in Ioi 0, μ * exp (-μ * a) *
    siteOccupancy ρ σ μ (stationaryFreeSiteFraction ρ σ μ) a ^ k *
    (1 - siteOccupancy ρ σ μ (stationaryFreeSiteFraction ρ σ μ) a) ^ (n - k)

-- `q_k = (n - k + 1) P_{k - 1} / ∑_{l ≤ n} (n - l) P_l` for `k ≥ 1`, the share of the free binding
-- sites that individuals with `k - 1` partners hold, and `q_0 = 0`; `x / 0 = 0`.
noncomputable def newPartnerDegreeDist (n : ℕ) (ρ σ μ : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => ((n : ℝ) - k) * stationaryDegreeDist n ρ σ μ k /
      ∑ l ∈ range (n + 1), ((n : ℝ) - l) * stationaryDegreeDist n ρ σ μ l

-- `Q_k = k P_k / ∑_{l ≤ n} l P_l`, the share of the occupied binding sites that individuals with
-- `k` partners hold; `x / 0 = 0`.
noncomputable def partnershipEndDegreeDist (n : ℕ) (ρ σ μ : ℝ) (k : ℕ) : ℝ :=
  k * stationaryDegreeDist n ρ σ μ k / ∑ l ∈ range (n + 1), (l : ℝ) * stationaryDegreeDist n ρ σ μ l

end

/-! ### The partner-count rate matrix -/

section RateMatrix

variable {n : ℕ} {ρ σ μ F : ℝ}

-- The entries of `partnerRate` as the sum of an upward, a downward and a diagonal part.
private lemma partnerRate_apply_eq (i j : Fin (n + 1)) :
    partnerRate n ρ σ μ F i j =
      (if (j : ℕ) = i + 1 then ρ * F * ((n : ℝ) - (i : ℕ)) else 0) +
      (if (i : ℕ) = j + 1 then (σ + μ) * (i : ℕ) else 0) -
      (if (i : ℕ) = j then ρ * F * ((n : ℝ) - (i : ℕ)) + (σ + μ) * (i : ℕ) else 0) := by
  simp only [partnerRate, Matrix.of_apply]
  split_ifs <;> first | (exfalso; omega) | ring

-- A sum over `Fin (n + 1)` picking out the index of value `m`.
private lemma sum_fin_ite_val_eq (f : ℕ → ℝ) (m : ℕ) :
    ∑ j : Fin (n + 1), (if (j : ℕ) = m then f j else 0) = if m ≤ n then f m else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j = m then f j else 0) (n + 1), sum_ite_eq']
  simp only [Finset.mem_range, Nat.lt_succ_iff]

-- Row action of `partnerRate` on a function of the number of partners: the upward rate is `0`
-- at `i = n` and the downward rate is `0` at `i = 0`, so no boundary case appears.
private lemma sum_partnerRate_mul (g : ℕ → ℝ) (i : Fin (n + 1)) :
    ∑ j, partnerRate n ρ σ μ F i j * g j =
      ρ * F * ((n : ℝ) - (i : ℕ)) * (g (i + 1) - g i) +
        (σ + μ) * (i : ℕ) * (g (i - 1) - g i) := by
  have hi := i.isLt
  have hA : ∑ j : Fin (n + 1), (if (j : ℕ) = i + 1 then ρ * F * ((n : ℝ) - (i : ℕ)) else 0) *
      g j = ρ * F * ((n : ℝ) - (i : ℕ)) * g (i + 1) := by
    simp_rw [ite_mul, zero_mul]
    rw [sum_fin_ite_val_eq (fun j => ρ * F * ((n : ℝ) - (i : ℕ)) * g j)]
    split_ifs with h
    · rfl
    · have : (i : ℕ) = n := by omega
      simp [this]
  have hB : ∑ j : Fin (n + 1), (if (i : ℕ) = j + 1 then (σ + μ) * (i : ℕ) else 0) * g j =
      (σ + μ) * (i : ℕ) * g (i - 1) := by
    rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
    · simp [h]
    · have hc (j : Fin (n + 1)) : ((i : ℕ) = j + 1) ↔ ((j : ℕ) = i - 1) := by omega
      simp_rw [hc, ite_mul, zero_mul]
      rw [sum_fin_ite_val_eq (fun j => (σ + μ) * (i : ℕ) * g j), ite_eq_left (by omega)]
  have hC : ∑ j : Fin (n + 1), (if (i : ℕ) = j then ρ * F * ((n : ℝ) - (i : ℕ)) +
      (σ + μ) * (i : ℕ) else 0) * g j =
      (ρ * F * ((n : ℝ) - (i : ℕ)) + (σ + μ) * (i : ℕ)) * g i := by
    have hc (j : Fin (n + 1)) : ((i : ℕ) = j) ↔ ((j : ℕ) = i) := eq_comm
    simp_rw [hc, ite_mul, zero_mul]
    rw [sum_fin_ite_val_eq (fun j => (ρ * F * ((n : ℝ) - (i : ℕ)) + (σ + μ) * (i : ℕ)) * g j),
      ite_eq_left (by omega)]
  have hsplit : ∑ j, partnerRate n ρ σ μ F i j * g j =
      (∑ j : Fin (n + 1), (if (j : ℕ) = i + 1 then ρ * F * ((n : ℝ) - (i : ℕ)) else 0) * g j) +
      (∑ j : Fin (n + 1), (if (i : ℕ) = j + 1 then (σ + μ) * (i : ℕ) else 0) * g j) -
      (∑ j : Fin (n + 1), (if (i : ℕ) = j then ρ * F * ((n : ℝ) - (i : ℕ)) +
        (σ + μ) * (i : ℕ) else 0) * g j) := by
    rw [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [partnerRate_apply_eq]
    ring
  rw [hsplit, hA, hB, hC]
  ring

-- The rows of `partnerRate` sum to `0`.
private lemma sum_partnerRate (i : Fin (n + 1)) : ∑ j, partnerRate n ρ σ μ F i j = 0 := by
  simpa using sum_partnerRate_mul (n := n) (ρ := ρ) (σ := σ) (μ := μ) (F := F) (fun _ => 1) i

-- The drift of the number of free sites `n - k` under `partnerRate`.
private lemma sum_partnerRate_mul_free (i : Fin (n + 1)) :
    ∑ j : Fin (n + 1), partnerRate n ρ σ μ F i j * ((n : ℝ) - (j : ℕ)) =
      -(ρ * F * ((n : ℝ) - (i : ℕ))) + (σ + μ) * (i : ℕ) := by
  rw [sum_partnerRate_mul (fun m => (n : ℝ) - m) i]
  rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
  · rw [h]
    push_cast
    ring
  · rw [Nat.cast_sub (by omega : 1 ≤ (i : ℕ))]
    push_cast
    ring

-- Column action of `partnerRate` on a vector given by a function of the number of partners.
private lemma sum_mul_partnerRate (B : ℕ → ℝ) (k : Fin (n + 1)) :
    ∑ i : Fin (n + 1), B i * partnerRate n ρ σ μ F i k =
      (if 1 ≤ (k : ℕ) then ρ * F * ((n : ℝ) - ((k : ℕ) - 1 : ℕ)) * B ((k : ℕ) - 1) else 0) +
      (if (k : ℕ) + 1 ≤ n then (σ + μ) * ((k : ℕ) + 1 : ℕ) * B ((k : ℕ) + 1) else 0) -
      (ρ * F * ((n : ℝ) - (k : ℕ)) + (σ + μ) * (k : ℕ)) * B k := by
  have hk := k.isLt
  have hA : ∑ i : Fin (n + 1), B i * (if (k : ℕ) = i + 1 then ρ * F * ((n : ℝ) - (i : ℕ))
      else 0) =
      if 1 ≤ (k : ℕ) then ρ * F * ((n : ℝ) - ((k : ℕ) - 1 : ℕ)) * B ((k : ℕ) - 1) else 0 := by
    rcases Nat.eq_zero_or_pos (k : ℕ) with h | h
    · simp [h]
    · have hc (i : Fin (n + 1)) : ((k : ℕ) = i + 1) ↔ ((i : ℕ) = k - 1) := by omega
      simp_rw [hc, mul_ite, mul_zero]
      rw [sum_fin_ite_val_eq (fun i => B i * (ρ * F * ((n : ℝ) - (i : ℕ)))), ite_eq_left (by omega),
        ite_eq_left (by omega)]
      ring
  have hB : ∑ i : Fin (n + 1), B i * (if (i : ℕ) = k + 1 then (σ + μ) * (i : ℕ) else 0) =
      if (k : ℕ) + 1 ≤ n then (σ + μ) * ((k : ℕ) + 1 : ℕ) * B ((k : ℕ) + 1) else 0 := by
    simp_rw [mul_ite, mul_zero]
    rw [sum_fin_ite_val_eq (fun i => B i * ((σ + μ) * (i : ℕ)))]
    split_ifs <;> ring
  have hC : ∑ i : Fin (n + 1), B i * (if (i : ℕ) = k then ρ * F * ((n : ℝ) - (i : ℕ)) +
      (σ + μ) * (i : ℕ) else 0) =
      (ρ * F * ((n : ℝ) - (k : ℕ)) + (σ + μ) * (k : ℕ)) * B k := by
    simp_rw [mul_ite, mul_zero]
    rw [sum_fin_ite_val_eq (fun i => B i * (ρ * F * ((n : ℝ) - (i : ℕ)) + (σ + μ) * (i : ℕ))),
      ite_eq_left (by omega)]
    ring
  have hsplit : ∑ i : Fin (n + 1), B i * partnerRate n ρ σ μ F i k =
      (∑ i : Fin (n + 1), B i * (if (k : ℕ) = i + 1 then ρ * F * ((n : ℝ) - (i : ℕ)) else 0)) +
      (∑ i : Fin (n + 1), B i * (if (i : ℕ) = k + 1 then (σ + μ) * (i : ℕ) else 0)) -
      (∑ i : Fin (n + 1), B i * (if (i : ℕ) = k then ρ * F * ((n : ℝ) - (i : ℕ)) +
        (σ + μ) * (i : ℕ) else 0)) := by
    rw [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [partnerRate_apply_eq]
    ring
  rw [hsplit, hA, hB, hC]

-- `partnerRate n ρ σ μ F` is a rate matrix when `ρ, F ≥ 0` and `σ + μ ≥ 0`.
private lemma isRateMatrix_partnerRate (hρ : 0 ≤ ρ) (hF : 0 ≤ F) (hσμ : 0 ≤ σ + μ) :
    IsRateMatrix (partnerRate n ρ σ μ F) where
  nonneg_of_ne i j hij := by
    have hi := i.isLt
    have hne : ¬ (i : ℕ) = j := fun h => hij (Fin.ext h)
    have hu : (0 : ℝ) ≤ ρ * F * ((n : ℝ) - (i : ℕ)) := by
      have : (0 : ℝ) ≤ (n : ℝ) - (i : ℕ) := by
        rw [sub_nonneg]
        exact_mod_cast (by omega : (i : ℕ) ≤ n)
      positivity
    rw [partnerRate_apply_eq, ite_eq_right hne, sub_zero]
    have h1 : (0 : ℝ) ≤ if (j : ℕ) = i + 1 then ρ * F * ((n : ℝ) - (i : ℕ)) else 0 := by
      split_ifs
      · exact hu
      · exact le_rfl
    have h2 : (0 : ℝ) ≤ if (i : ℕ) = j + 1 then (σ + μ) * (i : ℕ) else 0 := by
      split_ifs <;> positivity
    exact add_nonneg h1 h2
  sum_row := sum_partnerRate

end RateMatrix

/-! ### The closed equation for the free-site fraction and its limit -/

section Closure

variable {n : ℕ} {ρ σ μ : ℝ}

-- `n F = ∑ k, (n - k) x k`.
private lemma mul_freeSiteFraction (hn : n ≠ 0) (x : Fin (n + 1) → ℝ) :
    (n : ℝ) * freeSiteFraction n x = ∑ k : Fin (n + 1), ((n : ℝ) - (k : ℕ)) * x k := by
  rw [freeSiteFraction, mul_div_cancel₀ _ (by exact_mod_cast hn)]

private lemma freeSiteFraction_nonneg {x : Fin (n + 1) → ℝ} (hx : ∀ k, 0 ≤ x k) :
    0 ≤ freeSiteFraction n x := by
  unfold freeSiteFraction
  refine div_nonneg (sum_nonneg fun k _ => mul_nonneg ?_ (hx k)) (Nat.cast_nonneg _)
  have := k.isLt
  rw [sub_nonneg]
  exact_mod_cast (by omega : (k : ℕ) ≤ n)

private lemma sum_vecMul_partnerRate (F : ℝ) (x : Fin (n + 1) → ℝ) :
    ∑ k, (x ᵥ* partnerRate n ρ σ μ F) k = 0 := by
  simp only [Matrix.vecMul, dotProduct]
  rw [sum_comm]
  simp [← mul_sum, sum_partnerRate]

private lemma sum_free_vecMul_partnerRate (F : ℝ) (x : Fin (n + 1) → ℝ) :
    ∑ k : Fin (n + 1), ((n : ℝ) - (k : ℕ)) * (x ᵥ* partnerRate n ρ σ μ F) k =
      ∑ i : Fin (n + 1), x i * (-(ρ * F * ((n : ℝ) - (i : ℕ))) + (σ + μ) * (i : ℕ)) := by
  simp only [Matrix.vecMul, dotProduct, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_partnerRate_mul_free i, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

private lemma sum_single_zero (f : Fin (n + 1) → ℝ) :
    ∑ k : Fin (n + 1), f k * (Pi.single 0 1 : Fin (n + 1) → ℝ) k = f 0 := by
  simp [Pi.single_apply]

-- The total mass of the population changes as `μ (1 - ∑ x)`.
private lemma sum_populationField (x : Fin (n + 1) → ℝ) :
    ∑ k, populationField n ρ σ μ x k = μ * (1 - ∑ k, x k) := by
  simp only [populationField, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    sum_add_distrib, sum_vecMul_partnerRate, add_zero, ← mul_sum, sum_sub_distrib]
  simp

-- The free-site fraction changes as `μ (1 - F) - ρ F² + (σ + μ) (∑ x - F)`.
private lemma free_populationField (hn : n ≠ 0) (x : Fin (n + 1) → ℝ) :
    (∑ k : Fin (n + 1), ((n : ℝ) - (k : ℕ)) * populationField n ρ σ μ x k) / n =
      μ * (1 - freeSiteFraction n x) - ρ * freeSiteFraction n x ^ 2 +
        (σ + μ) * (∑ k, x k - freeSiteFraction n x) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hF := mul_freeSiteFraction hn x
  have hmass : ∑ i : Fin (n + 1), x i * ((i : ℕ) : ℝ) =
      (n : ℝ) * ∑ k, x k - (n : ℝ) * freeSiteFraction n x := by
    rw [hF, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    ring
  have hsum : ∑ k : Fin (n + 1), ((n : ℝ) - (k : ℕ)) * populationField n ρ σ μ x k =
      μ * (n - n * freeSiteFraction n x) +
        ∑ i : Fin (n + 1), x i * (-(ρ * freeSiteFraction n x * ((n : ℝ) - (i : ℕ))) +
          (σ + μ) * (i : ℕ)) := by
    simp only [populationField, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_add,
      sum_add_distrib, sum_free_vecMul_partnerRate]
    congr 1
    have h1 : ∑ k : Fin (n + 1), ((n : ℝ) - (k : ℕ)) * (μ * ((Pi.single 0 1 : Fin (n + 1) → ℝ) k
        - x k)) = μ * (∑ k : Fin (n + 1), ((n : ℝ) - (k : ℕ)) *
          (Pi.single 0 1 : Fin (n + 1) → ℝ) k) -
            μ * ∑ k : Fin (n + 1), ((n : ℝ) - (k : ℕ)) * x k := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      ring
    rw [h1, sum_single_zero, ← hF]
    simp only [Fin.val_zero, Nat.cast_zero, sub_zero]
    ring
  rw [hsum, div_eq_iff hn']
  have hexp : ∑ i : Fin (n + 1), x i * (-(ρ * freeSiteFraction n x * ((n : ℝ) - (i : ℕ))) +
      (σ + μ) * (i : ℕ)) = -(ρ * freeSiteFraction n x) * (n * freeSiteFraction n x) +
        (σ + μ) * ∑ i : Fin (n + 1), x i * ((i : ℕ) : ℝ) := by
    rw [hF, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [hexp, hmass]
  ring

-- Derivatives of the total mass and of the free-site fraction along a solution.
private lemma hasDerivWithinAt_sum {x : ℝ → Fin (n + 1) → ℝ} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x (populationField n ρ σ μ (x t)) s t) :
    HasDerivWithinAt (fun u => ∑ k, x u k) (μ * (1 - ∑ k, x t k)) s t := by
  rw [← sum_populationField]
  exact HasDerivWithinAt.fun_sum fun k _ => hasDerivWithinAt_pi.1 hx k

private lemma hasDerivWithinAt_freeSiteFraction (hn : n ≠ 0) {x : ℝ → Fin (n + 1) → ℝ}
    {s : Set ℝ} {t : ℝ} (hx : HasDerivWithinAt x (populationField n ρ σ μ (x t)) s t) :
    HasDerivWithinAt (fun u => freeSiteFraction n (x u))
      (μ * (1 - freeSiteFraction n (x t)) - ρ * freeSiteFraction n (x t) ^ 2 +
        (σ + μ) * (∑ k, x t k - freeSiteFraction n (x t))) s t := by
  rw [← free_populationField hn]
  exact (HasDerivWithinAt.fun_sum fun k _ =>
    (hasDerivWithinAt_pi.1 hx k).const_mul ((n : ℝ) - (k : ℕ))).div_const (n : ℝ)

-- The total mass stays equal to `1` on `[0, ∞)`.
private lemma sum_eq_one_of_solution {x : ℝ → Fin (n + 1) → ℝ}
    (hx : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (populationField n ρ σ μ (x t)) (Ici 0) t)
    (h0 : ∑ k, x 0 k = 1) : ∀ t ∈ Ici (0 : ℝ), ∑ k, x t k = 1 := by
  set D : ℝ → ℝ := fun u => (∑ k, x u k - 1) * exp (μ * u) with hD
  have hDd : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt D 0 (Ici 0) u := by
    intro u hu
    have h := ((hasDerivWithinAt_sum (hx u hu)).sub_const 1).fun_mul
      (((hasDerivAt_id u).const_mul μ).exp.hasDerivWithinAt (s := Ici 0))
    have e : μ * (1 - ∑ k, x u k) * rexp (μ * id u) +
        (∑ k, x u k - 1) * (rexp (μ * id u) * (μ * 1)) = 0 := by
      simp only [id]
      ring
    rw [e] at h
    exact h
  intro t ht
  have hcont : ContinuousOn D (Icc 0 t) := fun u hu =>
    ((hDd u hu.1).continuousWithinAt).mono Icc_subset_Ici_self
  have hc := constant_of_has_deriv_right_zero hcont
    (fun u hu => (hDd u hu.1).mono (Ici_subset_Ici.2 hu.1)) t ⟨ht, le_rfl⟩
  simp only [hD, h0, sub_self, zero_mul, mul_eq_zero, exp_ne_zero, or_false] at hc
  linarith

-- Every solution of `F' = s (1 - F) - ρ F²` on `[0, ∞)` with `F 0 ≥ 0` tends to the positive
-- root `F̄` of `ρ F² + s F = s`.
private lemma tendsto_of_closedEquation {s ρ Fb : ℝ} (hs : 0 < s) (hρ : 0 < ρ) (hFb : 0 < Fb)
    (hq : ρ * Fb ^ 2 + s * Fb = s) {F : ℝ → ℝ}
    (hF : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt F (s * (1 - F t) - ρ * F t ^ 2) (Ici 0) t)
    (h0 : 0 ≤ F 0) : Tendsto F atTop (𝓝 Fb) := by
  have hcont : ContinuousOn F (Ici 0) := fun t ht => (hF t ht).continuousWithinAt
  have hnn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ F t := by
    intro t ht
    have h := image_le_of_deriv_right_lt_deriv_boundary (f := fun u => -F u)
      (f' := fun u => -(s * (1 - F u) - ρ * F u ^ 2)) (a := 0) (b := t)
      (hcont.neg.mono Icc_subset_Ici_self)
      (fun u hu => ((hF u hu.1).mono (Ici_subset_Ici.2 hu.1)).fun_neg)
      (B := fun _ => 0) (B' := fun _ => 0) (by simpa using h0) (fun _ => hasDerivAt_const _ _)
      (fun u _ hu => by
        have : F u = 0 := by linarith
        simp only [this]
        linarith) ⟨ht, le_rfl⟩
    linarith
  set κ := s + ρ * Fb with hκ_def
  have hκ : 0 < κ := by positivity
  set W : ℝ → ℝ := fun u => (F u - Fb) ^ 2 * exp (2 * κ * u) with hW_def
  have hW : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt W
      (-(2 * ρ * F u * (F u - Fb) ^ 2 * exp (2 * κ * u))) (Ici 0) u := by
    intro u hu
    have h := (((hF u hu).sub_const Fb).fun_pow 2).fun_mul
      (((hasDerivAt_id u).const_mul (2 * κ)).exp.hasDerivWithinAt (s := Ici 0))
    refine h.congr_deriv ?_
    simp only [id, hκ_def]
    linear_combination (-2 * (F u - Fb) * Real.exp (2 * (s + ρ * Fb) * u)) * hq
  have hWle : ∀ t ∈ Ici (0 : ℝ), W t ≤ W 0 := by
    intro t ht
    exact image_le_of_deriv_right_le_deriv_boundary (f := W) (a := 0) (b := t)
      (fun u hu => ((hW u hu.1).continuousWithinAt).mono Icc_subset_Ici_self)
      (fun u hu => (hW u hu.1).mono (Ici_subset_Ici.2 hu.1)) (B := fun _ => W 0)
      (B' := fun _ => 0) le_rfl continuousOn_const (fun _ _ => hasDerivWithinAt_const _ _ _)
      (fun u hu => by
        have := hnn u hu.1
        have : 0 ≤ 2 * ρ * F u * (F u - Fb) ^ 2 * exp (2 * κ * u) := by positivity
        linarith) ⟨ht, le_rfl⟩
  have hbound : ∀ t ∈ Ici (0 : ℝ), |F t - Fb| ≤ |F 0 - Fb| * exp (-κ * t) := by
    intro t ht
    have h := hWle t ht
    simp only [hW_def, mul_zero, exp_zero, mul_one] at h
    have hsq : |F t - Fb| ^ 2 ≤ (|F 0 - Fb| * exp (-κ * t)) ^ 2 := by
      rw [sq_abs, mul_pow, sq_abs, ← exp_nat_mul]
      have he : exp (2 * κ * t) * exp ((2 : ℕ) * (-κ * t)) = 1 := by
        rw [← exp_add]
        simp only [Nat.cast_ofNat]
        ring_nf
        exact exp_zero
      have hpos := exp_pos (2 * κ * t)
      calc (F t - Fb) ^ 2 = (F t - Fb) ^ 2 * exp (2 * κ * t) * exp ((2 : ℕ) * (-κ * t)) := by
            rw [mul_assoc, he, mul_one]
        _ ≤ (F 0 - Fb) ^ 2 * exp ((2 : ℕ) * (-κ * t)) :=
            mul_le_mul_of_nonneg_right h (exp_pos _).le
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).1 hsq
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun t => |F 0 - Fb| * exp (-κ * t))
    (Eventually.of_forall fun t => norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with t ht
    rw [Real.norm_eq_abs]
    exact hbound t ht
  · simpa using (MathlibExt.Biology.Biophysics.CompartmentKinetics.tendsto_exp_neg_mul hκ).const_mul
      |F 0 - Fb|

end Closure

/-! ### The equilibrium free-site fraction -/

section Equilibrium

variable {ρ σ μ : ℝ}

-- `F̄` lies in `(0, 1)` and solves `ρ F̄² + (σ + 2μ) F̄ = σ + 2μ`.
private lemma stationaryFreeSiteFraction_spec (hρ : 0 < ρ) (hs : 0 < σ + 2 * μ) :
    0 < stationaryFreeSiteFraction ρ σ μ ∧ stationaryFreeSiteFraction ρ σ μ < 1 ∧
      ρ * stationaryFreeSiteFraction ρ σ μ ^ 2 +
        (σ + 2 * μ) * stationaryFreeSiteFraction ρ σ μ = σ + 2 * μ := by
  set s := σ + 2 * μ with hs_def
  have hD : 0 ≤ s * (4 * ρ + s) := by positivity
  have hsq : √(s * (4 * ρ + s)) ^ 2 = s * (4 * ρ + s) := Real.sq_sqrt hD
  have hlt : s < √(s * (4 * ρ + s)) := by
    rw [Real.lt_sqrt hs.le]
    nlinarith
  have hlt' : √(s * (4 * ρ + s)) < s + 2 * ρ := by
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith
  have hF : stationaryFreeSiteFraction ρ σ μ = (√(s * (4 * ρ + s)) - s) / (2 * ρ) := by
    simp only [stationaryFreeSiteFraction, hs_def]
    ring_nf
  rw [hF]
  set r := √(s * (4 * ρ + s))
  refine ⟨div_pos (by linarith) (by positivity), (div_lt_one (by positivity)).2 (by linarith), ?_⟩
  field_simp
  linear_combination hsq

end Equilibrium

/-! ### The occupancy of a binding site and the binomial law of the number of partners -/

section Occupancy

open MathlibExt.Biology.Biophysics.CompartmentKinetics

variable {n : ℕ} {ρ σ μ F : ℝ}

-- `ε` is the constant-input relaxation `amount` of `A' = ρF - (ρF + σ + μ) A` from `A(0) = 0`.
private lemma siteOccupancy_eq_amount (hc : ρ * F + σ + μ ≠ 0) (a : ℝ) :
    siteOccupancy ρ σ μ F a = amount (ρ * F + σ + μ) (ρ * F) 0 a := by
  rw [amount_eq_of_ne_zero hc]
  simp only [siteOccupancy]
  ring

private lemma siteOccupancy_zero : siteOccupancy ρ σ μ F 0 = 0 := by
  simp [siteOccupancy]

private lemma hasDerivAt_siteOccupancy (hc : ρ * F + σ + μ ≠ 0) (a : ℝ) :
    HasDerivAt (siteOccupancy ρ σ μ F)
      (ρ * F * (1 - siteOccupancy ρ σ μ F a) - (σ + μ) * siteOccupancy ρ σ μ F a) a := by
  rw [funext (siteOccupancy_eq_amount hc)]
  exact (hasDerivAt_amount (ρ * F + σ + μ) (ρ * F) 0 a).congr_deriv (by ring)

private lemma continuous_siteOccupancy (hc : ρ * F + σ + μ ≠ 0) :
    Continuous (siteOccupancy ρ σ μ F) :=
  continuous_iff_continuousAt.2 fun a => (hasDerivAt_siteOccupancy hc a).continuousAt

-- Uniqueness: a solution of `y' = ρF (1 - y) - (σ + μ) y` on `[0, ∞)` with `y 0 = 0` is `ε`.
private lemma eq_siteOccupancy (hc : ρ * F + σ + μ ≠ 0) {y : ℝ → ℝ} (h0 : y 0 = 0)
    (hy : ∀ a, 0 ≤ a → HasDerivAt y (ρ * F * (1 - y a) - (σ + μ) * y a) a) {a : ℝ}
    (ha : 0 ≤ a) : y a = siteOccupancy ρ σ μ F a := by
  have hsol : IsSolution (ρ * F + σ + μ) (ρ * F) y := fun t ht => (hy t ht).congr_deriv (by ring)
  rw [hsol.eq_amount ha, h0, siteOccupancy_eq_amount hc]

private lemma siteOccupancy_mem_Icc (hρF : 0 ≤ ρ * F) (hσμ : 0 ≤ σ + μ) (hc : 0 < ρ * F + σ + μ)
    {a : ℝ} (ha : 0 ≤ a) : siteOccupancy ρ σ μ F a ∈ Icc (0 : ℝ) 1 := by
  have he : exp (-(ρ * F + σ + μ) * a) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
  have he' := exp_pos (-(ρ * F + σ + μ) * a)
  have hr : ρ * F / (ρ * F + σ + μ) ≤ 1 := (div_le_one hc).2 (by linarith)
  have hr' : 0 ≤ ρ * F / (ρ * F + σ + μ) := div_nonneg hρF hc.le
  simp only [siteOccupancy, Set.mem_Icc]
  constructor
  · exact mul_nonneg hr' (by linarith)
  · calc ρ * F / (ρ * F + σ + μ) * (1 - exp (-(ρ * F + σ + μ) * a)) ≤ 1 * 1 :=
          mul_le_mul hr (by linarith) (by linarith) zero_le_one
      _ = 1 := one_mul 1

-- The binomial weight `C(n, k) e^k (1 - e)^(n - k)`.
private noncomputable def binomWeight (n : ℕ) (e : ℝ) (k : ℕ) : ℝ :=
  (n.choose k : ℝ) * e ^ k * (1 - e) ^ (n - k)

private lemma binomWeight_of_lt {k : ℕ} (h : n < k) (e : ℝ) : binomWeight n e k = 0 := by
  simp [binomWeight, Nat.choose_eq_zero_of_lt h]

private lemma binomWeight_mem_Icc {e : ℝ} (he : e ∈ Icc (0 : ℝ) 1) (k : ℕ) :
    binomWeight n e k ∈ Icc (0 : ℝ) 1 := by
  have h1 : 0 ≤ 1 - e := by linarith [he.2]
  have hnn : 0 ≤ binomWeight n e k := by
    have := he.1
    unfold binomWeight
    positivity
  refine ⟨hnn, ?_⟩
  rcases le_or_gt k n with hk | hk
  · have hsum : ∑ m ∈ range (n + 1), binomWeight n e m = 1 := by
      have := (add_pow e (1 - e) n).symm
      rw [add_sub_cancel, one_pow] at this
      rw [← this]
      refine sum_congr rfl fun m _ => ?_
      simp only [binomWeight]
      ring
    rw [← hsum]
    exact single_le_sum (f := fun m => binomWeight n e m)
      (fun m _ => by have := he.1; unfold binomWeight; positivity)
      (mem_range.2 (by omega))
  · rw [binomWeight_of_lt hk]
    exact zero_le_one

private lemma sum_binomWeight (e : ℝ) : ∑ m ∈ range (n + 1), binomWeight n e m = 1 := by
  have := (add_pow e (1 - e) n).symm
  rw [add_sub_cancel, one_pow] at this
  rw [← this]
  refine sum_congr rfl fun m _ => ?_
  simp only [binomWeight]
  ring

-- The binomial mean `∑ k C(n, k) e^k (1 - e)^(n - k) = n e`, from the Bernstein polynomials.
private lemma sum_mul_binomWeight (e : ℝ) :
    ∑ m ∈ range (n + 1), (m : ℝ) * binomWeight n e m = n * e := by
  have h := congrArg (Polynomial.eval e) (bernsteinPolynomial.sum_smul ℝ n)
  simp only [nsmul_eq_mul, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_natCast, Polynomial.eval_X] at h
  rw [← h]
  refine sum_congr rfl fun m _ => ?_
  simp [binomWeight, bernsteinPolynomial]

-- The derivative of a binomial weight along the occupancy, written as the column action of the
-- partner-count rates.
private lemma binomWeight_deriv_eq {k : ℕ} (hk : k ≤ n) (e r d : ℝ) :
    (n.choose k : ℝ) * ((k : ℝ) * e ^ (k - 1) * (r * (1 - e) - d * e) * (1 - e) ^ (n - k) +
      e ^ k * (((n - k : ℕ) : ℝ) * (1 - e) ^ (n - k - 1) * -(r * (1 - e) - d * e))) =
    (if 1 ≤ k then r * ((n : ℝ) - ((k - 1 : ℕ) : ℝ)) * binomWeight n e (k - 1) else 0) +
    (if k + 1 ≤ n then d * ((k + 1 : ℕ) : ℝ) * binomWeight n e (k + 1) else 0) -
    (r * ((n : ℝ) - k) + d * k) * binomWeight n e k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
  rcases k with _ | j <;> rcases m with _ | l
  · simp [binomWeight]
  · simp only [binomWeight, Nat.choose_zero_right, Nat.cast_one, CharP.cast_eq_zero, zero_mul,
      pow_zero, zero_add, Nat.sub_zero, one_mul, Nat.le_zero, one_ne_zero, ite_false,
      Nat.choose_one_right, mul_one]
    rw [ite_eq_left (by omega)]
    simp only [Nat.cast_add, Nat.cast_one, pow_one]
    rw [show l + 1 - 1 = l by omega]
    ring
  · simp only [binomWeight, add_zero, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
      pow_zero, mul_one, CharP.cast_eq_zero, zero_mul, mul_zero, add_zero, le_add_iff_nonneg_left,
      zero_le, ite_true]
    rw [ite_eq_right (by omega), Nat.add_sub_cancel, show j + 1 - j = 1 by omega,
      Nat.choose_succ_self_right]
    push_cast
    ring
  · have h1 : ((j + 1 + (l + 1)).choose (j + 1) : ℝ) * (j + 1) =
        ((j + 1 + (l + 1)).choose j : ℝ) * (l + 2) := by
      have := Nat.choose_succ_right_eq (j + 1 + (l + 1)) j
      rw [show j + 1 + (l + 1) - j = l + 2 by omega] at this
      exact_mod_cast this
    have h2 : ((j + 1 + (l + 1)).choose (j + 2) : ℝ) * (j + 2) =
        ((j + 1 + (l + 1)).choose (j + 1) : ℝ) * (l + 1) := by
      have := Nat.choose_succ_right_eq (j + 1 + (l + 1)) (j + 1)
      rw [show j + 1 + (l + 1) - (j + 1) = l + 1 by omega] at this
      exact_mod_cast this
    simp only [binomWeight]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), Nat.add_sub_cancel,
      show j + 1 + (l + 1) - j = l + 2 by omega,
      show j + 1 + (l + 1) - (j + 1) = l + 1 by omega,
      show j + 1 + (l + 1) - (j + 1 + 1) = l by omega, show l + 1 - 1 = l by omega]
    push_cast
    linear_combination (r * e ^ j * (1 - e) ^ (l + 2)) * h1 -
      (d * e ^ (j + 2) * (1 - e) ^ l) * h2

-- The binomial weights at the occupancy solve the forward equation of the partner-count chain.
private lemma hasDerivAt_binomVec (hc : ρ * F + σ + μ ≠ 0) (a : ℝ) :
    HasDerivAt (fun a => fun k : Fin (n + 1) => binomWeight n (siteOccupancy ρ σ μ F a) k)
      ((fun k : Fin (n + 1) => binomWeight n (siteOccupancy ρ σ μ F a) k) ᵥ*
        partnerRate n ρ σ μ F) a := by
  rw [hasDerivAt_pi]
  intro k
  have he := hasDerivAt_siteOccupancy hc a
  have hpow := (he.fun_pow (k : ℕ)).fun_mul ((he.const_sub 1).fun_pow (n - k))
  have h := hpow.const_mul ((n.choose k : ℕ) : ℝ)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun b => ?_)
  · change _ = ∑ i : Fin (n + 1), binomWeight n (siteOccupancy ρ σ μ F a) i *
      partnerRate n ρ σ μ F i k
    rw [sum_mul_partnerRate, ← binomWeight_deriv_eq (Nat.lt_succ_iff.1 k.isLt)]
  · simp only [binomWeight, mul_assoc]

-- At age `0` the binomial weights are those of the state with no partner.
private lemma binomVec_zero :
    (fun k : Fin (n + 1) => binomWeight n (siteOccupancy ρ σ μ F 0) k) = Pi.single 0 1 := by
  funext j
  simp only [siteOccupancy_zero, binomWeight, sub_zero, one_pow, mul_one, Pi.single_apply]
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
  · have : j = 0 := Fin.ext hj
    simp [this]
  · have : j ≠ 0 := fun h => by simp [h] at hj
    simp [this, zero_pow (Nat.pos_iff_ne_zero.1 hj)]

-- The partner-count chain started with no partner has the binomial law at the occupancy.
private lemma ctmcTransition_partnerRate (hc : ρ * F + σ + μ ≠ 0) (a : ℝ) (k : Fin (n + 1)) :
    ctmcTransition (partnerRate n ρ σ μ F) a 0 k = binomWeight n (siteOccupancy ρ σ μ F a) k := by
  set Q := partnerRate n ρ σ μ F
  let := Matrix.linftyOpNormedRing (n := Fin (n + 1)) (α := ℝ)
  let := Matrix.linftyOpNormedAlgebra (n := Fin (n + 1)) (R := ℝ) (α := ℝ)
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ →L[ℝ] (Fin (n + 1) → ℝ) :=
    (Matrix.vecMulBilin ℝ ℝ (Pi.single 0 1)).toContinuousLinearMap
  have hd (t : ℝ) : HasDerivAt (fun s => Pi.single 0 1 ᵥ* ctmcTransition Q s)
      ((Pi.single 0 1 ᵥ* ctmcTransition Q t) ᵥ* Q) t := by
    have h := L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const Q t)
    refine h.congr_deriv ?_
    change Pi.single 0 1 ᵥ* (NormedSpace.exp (t • Q) * Q) =
      (Pi.single 0 1 ᵥ* ctmcTransition Q t) ᵥ* Q
    rw [Matrix.vecMul_vecMul]
    rfl
  let B : ℝ → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
    fun _ => LinearMap.toContinuousLinearMap (Matrix.vecMulLinear Q)
  have huniq := ODE.existsUnique_hasDerivAt_eq_continuousLinearMap B 0
    (Pi.single 0 1) continuous_const
  obtain ⟨x, -, hx⟩ := huniq
  have e1 : (fun s => Pi.single 0 1 ᵥ* ctmcTransition Q s) = x :=
    hx _ ⟨by simp, fun t => by simpa [B] using hd t⟩
  have e2 : (fun a => fun k : Fin (n + 1) => binomWeight n (siteOccupancy ρ σ μ F a) k) = x := by
    exact hx _ ⟨binomVec_zero, fun t => by simpa [B] using hasDerivAt_binomVec hc t⟩
  have := congrFun (congrFun (e2.trans e1.symm) a) k
  simpa [Matrix.single_one_vecMul] using this.symm

end Occupancy

/-! ### Integrals against the exponential age density -/

section Integrals

variable {n : ℕ} {ρ σ μ F : ℝ}

-- `μ e^{-μ a} f a` is integrable on `(0, ∞)` for a continuous `f` bounded there.
private lemma integrableOn_expDensity_mul (hμ : 0 < μ) {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ a ∈ Ioi (0 : ℝ), |f a| ≤ C) :
    IntegrableOn (fun a => μ * exp (-μ * a) * f a) (Ioi 0) := by
  have hexp : IntegrableOn (fun a => μ * exp (-μ * a)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul μ
  refine hexp.mul_bdd (c := C) hf.aestronglyMeasurable ?_
  exact (ae_restrict_iff' measurableSet_Ioi).2
    (Eventually.of_forall fun a ha => by rw [Real.norm_eq_abs]; exact hC a ha)

-- `∫₀^∞ μ e^{-μ a} da = 1`.
private lemma integral_expDensity (hμ : 0 < μ) : ∫ a in Ioi (0 : ℝ), μ * exp (-μ * a) = 1 := by
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
  field_simp
  simp

-- `∫₀^∞ μ e^{-μ a} ε(a) da = ρF / (ρF + σ + 2μ)`.
private lemma integral_expDensity_mul_siteOccupancy (hμ : 0 < μ) (hc : 0 < ρ * F + σ + μ) :
    ∫ a in Ioi (0 : ℝ), μ * exp (-μ * a) * siteOccupancy ρ σ μ F a =
      ρ * F / (ρ * F + σ + 2 * μ) := by
  set c := ρ * F + σ + μ with hc_def
  have h1 (a : ℝ) : μ * exp (-μ * a) * siteOccupancy ρ σ μ F a =
      ρ * F / c * (μ * exp (-μ * a)) - ρ * F / c * μ * exp (-(μ + c) * a) := by
    simp only [siteOccupancy, ← hc_def]
    rw [show -(μ + c) * a = -μ * a + -c * a by ring, exp_add]
    ring
  simp_rw [h1]
  have hi1 : IntegrableOn (fun a => ρ * F / c * (μ * exp (-μ * a))) (Ioi 0) :=
    ((integrableOn_exp_mul_Ioi (by linarith) 0).const_mul μ).const_mul _
  have hi2 : IntegrableOn (fun a => ρ * F / c * μ * exp (-(μ + c) * a)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _
  rw [integral_sub hi1 hi2, integral_const_mul, integral_expDensity hμ, integral_const_mul,
    integral_exp_mul_Ioi (by linarith) 0]
  have hμc : μ + c ≠ 0 := by linarith
  have hc' : c ≠ 0 := hc.ne'
  rw [show ρ * F + σ + 2 * μ = μ + c by rw [hc_def]; ring, mul_zero, Real.exp_zero]
  field_simp
  ring

end Integrals

/-! ### The stationary degree distribution -/

section Stationary

open MathlibExt.Biology.Biophysics.CompartmentKinetics

variable {n : ℕ} {ρ σ μ : ℝ}

private lemma stationaryDegreeDist_eq (k : ℕ) :
    stationaryDegreeDist n ρ σ μ k = ∫ a in Ioi (0 : ℝ), μ * exp (-μ * a) *
      binomWeight n (siteOccupancy ρ σ μ (stationaryFreeSiteFraction ρ σ μ) a) k := by
  rw [stationaryDegreeDist, ← integral_const_mul]
  congr 1
  funext a
  simp only [binomWeight]
  ring

-- The stationary vector as a vector indexed by the number of partners.
private lemma sum_fin_stationary (f : ℕ → ℝ) :
    ∑ k : Fin (n + 1), f k * stationaryDegreeDist n ρ σ μ k =
      ∑ k ∈ range (n + 1), f k * stationaryDegreeDist n ρ σ μ k :=
  Fin.sum_univ_eq_sum_range (fun k => f k * stationaryDegreeDist n ρ σ μ k) (n + 1)

variable (hρ : 0 < ρ) (hσ : 0 ≤ σ) (hμ : 0 < μ)
include hρ hσ hμ

private lemma rate_pos : 0 < ρ * stationaryFreeSiteFraction ρ σ μ + σ + μ := by
  have := (stationaryFreeSiteFraction_spec hρ (by linarith : 0 < σ + 2 * μ)).1
  positivity

private lemma binomWeight_stationary_mem_Icc {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    binomWeight n (siteOccupancy ρ σ μ (stationaryFreeSiteFraction ρ σ μ) a) k ∈
      Icc (0 : ℝ) 1 := by
  have hF := (stationaryFreeSiteFraction_spec hρ (by linarith : 0 < σ + 2 * μ)).1
  exact binomWeight_mem_Icc (siteOccupancy_mem_Icc (by positivity) (by linarith)
    (rate_pos hρ hσ hμ) ha) k

private lemma continuous_binomWeight_stationary (k : ℕ) :
    Continuous fun a =>
      binomWeight n (siteOccupancy ρ σ μ (stationaryFreeSiteFraction ρ σ μ) a) k := by
  have hε := continuous_siteOccupancy (ρ := ρ) (σ := σ) (μ := μ)
    (F := stationaryFreeSiteFraction ρ σ μ) (rate_pos hρ hσ hμ).ne'
  unfold binomWeight
  fun_prop

private lemma integrableOn_binomWeight_stationary (k : ℕ) :
    IntegrableOn (fun a => μ * exp (-μ * a) *
      binomWeight n (siteOccupancy ρ σ μ (stationaryFreeSiteFraction ρ σ μ) a) k) (Ioi 0) :=
  integrableOn_expDensity_mul hμ (continuous_binomWeight_stationary hρ hσ hμ k) (C := 1)
    fun a ha => by
      have := binomWeight_stationary_mem_Icc hρ hσ hμ (le_of_lt ha) (n := n) k
      rw [abs_le]
      constructor <;> linarith [this.1, this.2]

private lemma stationaryDegreeDist_nonneg (k : ℕ) : 0 ≤ stationaryDegreeDist n ρ σ μ k := by
  rw [stationaryDegreeDist_eq]
  refine setIntegral_nonneg measurableSet_Ioi fun a ha => ?_
  have := (binomWeight_stationary_mem_Icc hρ hσ hμ (le_of_lt ha) (n := n) k).1
  positivity

private lemma sum_stationaryDegreeDist :
    ∑ k ∈ range (n + 1), stationaryDegreeDist n ρ σ μ k = 1 := by
  simp_rw [stationaryDegreeDist_eq]
  rw [← integral_finsetSum _ fun k _ => integrableOn_binomWeight_stationary hρ hσ hμ k]
  simp_rw [← mul_sum, sum_binomWeight, mul_one]
  exact integral_expDensity hμ

private lemma one_sub_stationaryFreeSiteFraction :
    1 - stationaryFreeSiteFraction ρ σ μ = ρ * stationaryFreeSiteFraction ρ σ μ /
      (ρ * stationaryFreeSiteFraction ρ σ μ + σ + 2 * μ) := by
  obtain ⟨hF0, -, hq⟩ := stationaryFreeSiteFraction_spec hρ (by linarith : 0 < σ + 2 * μ)
  have hpos : 0 < ρ * stationaryFreeSiteFraction ρ σ μ + σ + 2 * μ := by positivity
  rw [eq_div_iff hpos.ne']
  linear_combination -hq

private lemma sum_mul_stationaryDegreeDist :
    ∑ k ∈ range (n + 1), (k : ℝ) * stationaryDegreeDist n ρ σ μ k =
      n * (1 - stationaryFreeSiteFraction ρ σ μ) := by
  simp_rw [stationaryDegreeDist_eq, ← integral_const_mul]
  rw [← integral_finsetSum _ fun k _ =>
    (integrableOn_binomWeight_stationary hρ hσ hμ k).const_mul _]
  have h (a : ℝ) : ∑ k ∈ range (n + 1), (k : ℝ) * (μ * exp (-μ * a) *
      binomWeight n (siteOccupancy ρ σ μ (stationaryFreeSiteFraction ρ σ μ) a) k) =
      n * (μ * exp (-μ * a) * siteOccupancy ρ σ μ (stationaryFreeSiteFraction ρ σ μ) a) := by
    rw [show (∑ k ∈ range (n + 1), (k : ℝ) * (μ * exp (-μ * a) *
        binomWeight n (siteOccupancy ρ σ μ (stationaryFreeSiteFraction ρ σ μ) a) k)) =
        μ * exp (-μ * a) * ∑ k ∈ range (n + 1), (k : ℝ) *
          binomWeight n (siteOccupancy ρ σ μ (stationaryFreeSiteFraction ρ σ μ) a) k by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      ring, sum_mul_binomWeight]
    ring
  simp_rw [h]
  rw [integral_const_mul, integral_expDensity_mul_siteOccupancy hμ (rate_pos hρ hσ hμ),
    one_sub_stationaryFreeSiteFraction hρ hσ hμ]

private lemma freeSiteFraction_stationary (hn : n ≠ 0) :
    freeSiteFraction n (fun k : Fin (n + 1) => stationaryDegreeDist n ρ σ μ k) =
      stationaryFreeSiteFraction ρ σ μ := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [freeSiteFraction, sum_fin_stationary (fun k => (n : ℝ) - k), div_eq_iff hn']
  have h1 := sum_stationaryDegreeDist hρ hσ hμ (n := n)
  have h2 := sum_mul_stationaryDegreeDist hρ hσ hμ (n := n)
  simp_rw [sub_mul, sum_sub_distrib, ← mul_sum, h1, h2]
  ring

omit hρ hσ hμ in
private lemma stationaryDegreeDist_of_lt {k : ℕ} (hk : n < k) :
    stationaryDegreeDist n ρ σ μ k = 0 := by
  simp [stationaryDegreeDist, Nat.choose_eq_zero_of_lt hk]

private lemma sum_free_stationaryDegreeDist :
    ∑ l ∈ range (n + 1), ((n : ℝ) - l) * stationaryDegreeDist n ρ σ μ l =
      n * stationaryFreeSiteFraction ρ σ μ := by
  simp_rw [sub_mul, sum_sub_distrib, ← mul_sum, sum_stationaryDegreeDist hρ hσ hμ,
    sum_mul_stationaryDegreeDist hρ hσ hμ]
  ring

-- The stationary vector is an equilibrium of the population balance, by the fundamental theorem
-- of calculus on `(0, ∞)` for `μ e^{-μ a} b_k(a)`.
private lemma populationField_stationary (hn : n ≠ 0) :
    populationField n ρ σ μ (fun k : Fin (n + 1) => stationaryDegreeDist n ρ σ μ k) = 0 := by
  set Fb := stationaryFreeSiteFraction ρ σ μ with hFb_def
  set Q := partnerRate n ρ σ μ Fb with hQ_def
  set b : ℝ → Fin (n + 1) → ℝ := fun a k => binomWeight n (siteOccupancy ρ σ μ Fb a) k
    with hb_def
  have hc := rate_pos hρ hσ hμ
  have hb : ∀ a, HasDerivAt b (b a ᵥ* Q) a := hasDerivAt_binomVec hc.ne'
  have hbI : ∀ a, 0 ≤ a → ∀ i : Fin (n + 1), b a i ∈ Icc (0 : ℝ) 1 :=
    fun a ha i => binomWeight_stationary_mem_Icc hρ hσ hμ ha i
  have hbc : ∀ i : Fin (n + 1), Continuous fun a => b a i :=
    fun i => continuous_binomWeight_stationary hρ hσ hμ i
  funext k
  rw [populationField, freeSiteFraction_stationary hρ hσ hμ hn]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply]
  -- the column action of the rates commutes with the age average
  have hcol : ((fun k : Fin (n + 1) => stationaryDegreeDist n ρ σ μ k) ᵥ* Q) k =
      ∫ a in Ioi (0 : ℝ), μ * exp (-μ * a) * (b a ᵥ* Q) k := by
    simp only [Matrix.vecMul, dotProduct, stationaryDegreeDist_eq, ← integral_mul_const]
    rw [← integral_finsetSum _ fun (i : Fin (n + 1)) _ =>
      (integrableOn_binomWeight_stationary hρ hσ hμ (n := n) (i : ℕ)).mul_const (Q i k)]
    refine setIntegral_congr_fun measurableSet_Ioi fun a _ => ?_
    simp only [hb_def, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    ring
  -- bound and continuity of the column action
  have hQc : Continuous fun a => (b a ᵥ* Q) k := by
    simp only [Matrix.vecMul, dotProduct]
    exact continuous_finsetSum _ fun i _ => (hbc i).mul continuous_const
  have hQb : ∀ a ∈ Ioi (0 : ℝ), |(b a ᵥ* Q) k| ≤ ∑ i, |Q i k| := by
    intro a ha
    simp only [Matrix.vecMul, dotProduct]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    have := hbI a (le_of_lt ha) i
    calc |b a i| * |Q i k| ≤ 1 * |Q i k| := by
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          rw [abs_of_nonneg this.1]
          exact this.2
      _ = |Q i k| := one_mul _
  have hint2 : IntegrableOn (fun a => μ * exp (-μ * a) * (b a ᵥ* Q) k) (Ioi 0) :=
    integrableOn_expDensity_mul hμ hQc hQb
  have hint1 : IntegrableOn (fun a => μ * exp (-μ * a) * b a k) (Ioi 0) :=
    integrableOn_binomWeight_stationary hρ hσ hμ k
  -- the fundamental theorem of calculus
  have hderiv : ∀ a ∈ Ici (0 : ℝ), HasDerivAt (fun a => μ * exp (-μ * a) * b a k)
      (-μ * (μ * exp (-μ * a) * b a k) + μ * exp (-μ * a) * (b a ᵥ* Q) k) a := by
    intro a _
    have h := (((hasDerivAt_id a).const_mul (-μ)).exp.const_mul μ).fun_mul
      (hasDerivAt_pi.1 (hb a) k)
    refine h.congr_deriv ?_
    simp only [id]
    ring
  have hlim : Tendsto (fun a => μ * exp (-μ * a) * b a k) atTop (𝓝 0) := by
    have h0 : Tendsto (fun a : ℝ => μ * exp (-μ * a)) atTop (𝓝 0) := by
      simpa using (MathlibExt.Biology.Biophysics.CompartmentKinetics.tendsto_exp_neg_mul
        hμ).const_mul μ
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_ge_atTop 0] with a ha
    have := hbI a ha k
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) this.1)]
    calc μ * exp (-μ * a) * b a k ≤ μ * exp (-μ * a) * 1 :=
          mul_le_mul_of_nonneg_left this.2 (by have := exp_pos (-μ * a); positivity)
      _ = μ * exp (-μ * a) := mul_one _
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    ((hint1.const_mul (-μ)).add hint2) hlim
  rw [integral_add (hint1.const_mul (-μ)) hint2, integral_const_mul] at hftc
  have hP : ∫ a in Ioi (0 : ℝ), μ * exp (-μ * a) * b a k = stationaryDegreeDist n ρ σ μ k :=
    (stationaryDegreeDist_eq k).symm
  rw [hP] at hftc
  have hb0 : b 0 k = (Pi.single 0 1 : Fin (n + 1) → ℝ) k := congrFun binomVec_zero k
  rw [hcol]
  simp only [mul_zero, Real.exp_zero, mul_one, zero_sub] at hftc
  rw [hb0] at hftc
  linarith

-- Every stationary probability vector of the population balance is the stationary vector.
private lemma eq_stationary_of_populationField_eq_zero (hn : n ≠ 0) {x : Fin (n + 1) → ℝ}
    (hx0 : ∀ k, 0 ≤ x k) (hx1 : ∑ k, x k = 1) (hx : populationField n ρ σ μ x = 0) :
    x = fun k : Fin (n + 1) => stationaryDegreeDist n ρ σ μ k := by
  obtain ⟨hFb0, -, hq⟩ := stationaryFreeSiteFraction_spec hρ (by linarith : 0 < σ + 2 * μ)
  set Fb := stationaryFreeSiteFraction ρ σ μ with hFb_def
  have hFx : freeSiteFraction n x = Fb := by
    have h := free_populationField (ρ := ρ) (σ := σ) (μ := μ) hn x
    rw [hx] at h
    simp only [Pi.zero_apply, mul_zero, sum_const_zero, zero_div, hx1] at h
    have hF0 : 0 ≤ freeSiteFraction n x := freeSiteFraction_nonneg hx0
    have hprod : (freeSiteFraction n x - Fb) * (ρ * (freeSiteFraction n x + Fb) + (σ + 2 * μ)) =
        0 := by linear_combination h - hq
    rcases mul_eq_zero.1 hprod with h' | h'
    · linarith
    · have : 0 < ρ * (freeSiteFraction n x + Fb) + (σ + 2 * μ) := by positivity
      linarith
  set Q := partnerRate n ρ σ μ Fb with hQ_def
  have hQ : IsRateMatrix Q := isRateMatrix_partnerRate hρ.le hFb0.le (by linarith)
  have hP := populationField_stationary hρ hσ hμ hn
  rw [populationField, freeSiteFraction_stationary hρ hσ hμ hn] at hP
  rw [populationField, hFx] at hx
  set P : Fin (n + 1) → ℝ := fun k => stationaryDegreeDist n ρ σ μ k with hP_def
  have hxQ : x ᵥ* Q = -(μ • (Pi.single 0 1 - x)) := eq_neg_of_add_eq_zero_right hx
  have hPQ : P ᵥ* Q = -(μ • (Pi.single 0 1 - P)) := eq_neg_of_add_eq_zero_right hP
  have hd : (x - P) ᵥ* (Q - μ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) = 0 := by
    rw [Matrix.vecMul_sub, Matrix.sub_vecMul, Matrix.vecMul_smul, Matrix.vecMul_one, hxQ, hPQ]
    module
  have hdet : (Q - μ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)).det ≠ 0 := by
    refine det_ne_zero_of_sum_row_lt_diag fun i => ?_
    have hoff : ∀ j ∈ univ.erase i, ‖(Q - μ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) i j‖ =
        Q i j := by
      intro j hj
      have hji : j ≠ i := ne_of_mem_erase hj
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hji.symm, smul_zero, sub_zero]
      exact Real.norm_of_nonneg (hQ.nonneg_of_ne hji.symm)
    rw [sum_congr rfl hoff]
    have hdiag : ‖(Q - μ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) i i‖ = μ - Q i i := by
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        Real.norm_eq_abs, abs_of_neg (by linarith [hQ.diag_nonpos i])]
      ring
    rw [hdiag, hQ.diag_eq i]
    linarith
  exact sub_eq_zero.1 (Matrix.eq_zero_of_vecMul_eq_zero hdet hd)

-- The age average of the law of the partner-count chain is the stationary vector.
private lemma integral_ctmcTransition_stationary (k : Fin (n + 1)) :
    ∫ a in Ioi 0, μ * exp (-μ * a) *
        ctmcTransition (partnerRate n ρ σ μ (stationaryFreeSiteFraction ρ σ μ)) a 0 k =
      stationaryDegreeDist n ρ σ μ k := by
  rw [stationaryDegreeDist_eq]
  refine setIntegral_congr_fun measurableSet_Ioi fun a _ => ?_
  simp only [ctmcTransition_partnerRate (rate_pos hρ hσ hμ).ne' a k]

private lemma newPartnerDegreeDist_eq {k : ℕ} (hk : 1 ≤ k) :
    newPartnerDegreeDist n ρ σ μ k = ((n : ℝ) - k + 1) * stationaryDegreeDist n ρ σ μ (k - 1) /
      (n * stationaryFreeSiteFraction ρ σ μ) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [newPartnerDegreeDist]
  rw [sum_free_stationaryDegreeDist hρ hσ hμ, Nat.add_sub_cancel]
  push_cast
  ring

private lemma newPartnerDegreeDist_nonneg (hn : n ≠ 0) (k : ℕ) :
    0 ≤ newPartnerDegreeDist n ρ σ μ k := by
  have hFb := (stationaryFreeSiteFraction_spec hρ (by linarith : 0 < σ + 2 * μ)).1
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rcases k with _ | j
  · simp [newPartnerDegreeDist]
  · simp only [newPartnerDegreeDist]
    rw [sum_free_stationaryDegreeDist hρ hσ hμ]
    refine div_nonneg ?_ (by positivity)
    rcases le_or_gt j n with hj | hj
    · exact mul_nonneg (by rw [sub_nonneg]; exact_mod_cast hj)
        (stationaryDegreeDist_nonneg hρ hσ hμ j)
    · rw [stationaryDegreeDist_of_lt hj, mul_zero]

private lemma sum_newPartnerDegreeDist (hn : n ≠ 0) :
    ∑ k ∈ range (n + 1), newPartnerDegreeDist n ρ σ μ k = 1 := by
  have hFb := (stationaryFreeSiteFraction_spec hρ (by linarith : 0 < σ + 2 * μ)).1
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [sum_range_succ']
  simp only [newPartnerDegreeDist, add_zero]
  rw [sum_free_stationaryDegreeDist hρ hσ hμ, ← sum_div, div_eq_one_iff_eq (by positivity),
    ← sum_free_stationaryDegreeDist hρ hσ hμ, sum_range_succ]
  simp

private lemma partnershipEndDegreeDist_eq (k : ℕ) :
    partnershipEndDegreeDist n ρ σ μ k =
      k * stationaryDegreeDist n ρ σ μ k / (n * (1 - stationaryFreeSiteFraction ρ σ μ)) := by
  rw [partnershipEndDegreeDist, sum_mul_stationaryDegreeDist hρ hσ hμ]

private lemma partnershipEndDegreeDist_nonneg (hn : n ≠ 0) (k : ℕ) :
    0 ≤ partnershipEndDegreeDist n ρ σ μ k := by
  have hFb := (stationaryFreeSiteFraction_spec hρ (by linarith : 0 < σ + 2 * μ)).2.1
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h1 : 0 < 1 - stationaryFreeSiteFraction ρ σ μ := by linarith
  rw [partnershipEndDegreeDist_eq hρ hσ hμ]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (stationaryDegreeDist_nonneg hρ hσ hμ k))
    (by positivity)

private lemma sum_partnershipEndDegreeDist (hn : n ≠ 0) :
    ∑ k ∈ range (n + 1), partnershipEndDegreeDist n ρ σ μ k = 1 := by
  have hFb := (stationaryFreeSiteFraction_spec hρ (by linarith : 0 < σ + 2 * μ)).2.1
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h1 : 0 < 1 - stationaryFreeSiteFraction ρ σ μ := by linarith
  simp_rw [partnershipEndDegreeDist_eq hρ hσ hμ]
  rw [← sum_div, sum_mul_stationaryDegreeDist hρ hσ hμ, div_self (by positivity)]

end Stationary

/-- **Binding-site partnership network and its stationary degree distribution.** Let `n ≥ 1`,
`ρ > 0`, `σ ≥ 0` and `μ > 0`. Write
`F̄ = stationaryFreeSiteFraction ρ σ μ = (√((σ + 2μ)(4ρ + σ + 2μ)) - (σ + 2μ)) / (2ρ)`, which does
not depend on `n`;
`ε(a) = siteOccupancy ρ σ μ F̄ a = ρ F̄ / (ρ F̄ + σ + μ) · (1 - e^{-(ρ F̄ + σ + μ) a})`;
`P_k = stationaryDegreeDist n ρ σ μ k = C(n, k) ∫₀^∞ μ e^{-μ a} ε(a)^k (1 - ε(a))^(n - k) da`;
`q_k = newPartnerDegreeDist n ρ σ μ k`, the share `(n - k + 1) P_{k - 1} / ∑_{l ≤ n} (n - l) P_l`
of the free binding sites that individuals with `k - 1` partners hold (`q_0 = 0`): a newly
acquired partner is the holder of a free site chosen uniformly, and then has `k` partners; and
`Q_k = partnershipEndDegreeDist n ρ σ μ k`, the share `k P_k / ∑_{l ≤ n} l P_l` of the occupied
binding sites that individuals with `k` partners hold: a partnership has two ends, each an
occupied site, so one end of a uniformly chosen partnership is a uniformly chosen occupied site.
Then:

1. for `F ≥ 0`, `partnerRate n ρ σ μ F` is a rate matrix (`ProbabilityTheory.IsRateMatrix`), so
   its `ProbabilityTheory.ctmcTransition` is a transition function;
2. (closed equation) if `x : ℝ → Fin (n + 1) → ℝ` solves the balance equations
   `x' = populationField n ρ σ μ x` on `[0, ∞)` (with a right derivative at `0`) and
   `∑ k, x 0 k = 1`, then the free-site fraction `F(t) = freeSiteFraction n (x t)` satisfies
   `F' = μ + (σ + μ)(1 - F) - ρ F² - μ F` on `[0, ∞)`;
3. (limit) if moreover `x 0 k ≥ 0` for every `k`, then `F(t) → F̄` as `t → ∞`;
4. `0 < F̄ < 1` and `ρ F̄² + (σ + 2μ) F̄ = σ + 2μ`;
5. `ε(0) = 0` and `ε' = ρ F̄ (1 - ε) - (σ + μ) ε` at every `a`, and every `y : ℝ → ℝ` with
   `y(0) = 0` and `y' = ρ F̄ (1 - y) - (σ + μ) y` at every `a ≥ 0` equals `ε` on `[0, ∞)`;
6. with the free-site fraction held at `F̄`, a binding site that is free at age `0` is occupied at
   age `a ≥ 0` with probability `ε(a)`: for the free/occupied chain `partnerRate 1 ρ σ μ F̄`
   (state `0` free, `1` occupied), `ctmcTransition (partnerRate 1 ρ σ μ F̄) a 0 1 = ε(a)`;
7. with the free-site fraction held at `F̄`, an individual with no partner at age `0` has `k`
   partners at age `a ≥ 0` with the binomial probability
   `ctmcTransition (partnerRate n ρ σ μ F̄) a 0 k = C(n, k) ε(a)^k (1 - ε(a))^(n - k)`, and its
   expected number of partners at age `a` is `n ε(a)`;
8. (stationary degree distribution) averaging this probability over the age density `μ e^{-μ a}`
   gives `P_k`; `P_k ≥ 0` and `∑_{k ≤ n} P_k = 1`; the free-site fraction of `P` is `F̄`; `P` is an
   equilibrium of the balance equations, `populationField n ρ σ μ P = 0`; and every probability
   vector `x` with `populationField n ρ σ μ x = 0` is `P`;
9. `q_k = (n - k + 1) P_{k - 1} / (n F̄)` for `k ≥ 1`, `q_k ≥ 0`, and `∑_{k ≤ n} q_k = 1`;
10. `Q_k = k P_k / (n (1 - F̄))`, `Q_k ≥ 0`, and `∑_{k ≤ n} Q_k = 1`.

Source: K. Y. Leung, M. Kretzschmar and O. Diekmann, *SI infection on a dynamic partnership
network: characterization of R₀*, J. Math. Biol. 71(1) (2015) 1–56, Section 2: Lemma 1, that is
Eq. (4), the limit `F(t) → F̄` with Eq. (5), and the remark that `F̄` does not depend on `n`, for
the age-structured description (items 2 and 3); `ε(a)` as the probability that a binding site
is occupied at age `a`, and the formula for `P_k` as an average over the age density (1)
(items 6 and 8); Eq. (7) for `q_k` and Lemma 2, Eq. (8), for `Q_k`, each in both forms and as a
probability distribution (items 9 and 10). The balance equations, items 1, 4, 5 and 7, and the
equilibrium and uniqueness statements of item 8 are original to this formalization. -/
public theorem stationary_degree_distribution {n : ℕ} (hn : 1 ≤ n) {ρ σ μ : ℝ} (hρ : 0 < ρ)
    (hσ : 0 ≤ σ) (hμ : 0 < μ) :
    (∀ F, 0 ≤ F → IsRateMatrix (partnerRate n ρ σ μ F)) ∧
    (∀ x : ℝ → Fin (n + 1) → ℝ,
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (populationField n ρ σ μ (x t)) (Ici 0) t) →
      ∑ k, x 0 k = 1 →
      ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s => freeSiteFraction n (x s))
        (μ + (σ + μ) * (1 - freeSiteFraction n (x t)) - ρ * freeSiteFraction n (x t) ^ 2 -
          μ * freeSiteFraction n (x t)) (Ici 0) t) ∧
    (∀ x : ℝ → Fin (n + 1) → ℝ,
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (populationField n ρ σ μ (x t)) (Ici 0) t) →
      (∀ k, 0 ≤ x 0 k) → ∑ k, x 0 k = 1 →
      Tendsto (fun t => freeSiteFraction n (x t)) atTop (𝓝 (stationaryFreeSiteFraction ρ σ μ))) ∧
    0 < stationaryFreeSiteFraction ρ σ μ ∧ stationaryFreeSiteFraction ρ σ μ < 1 ∧
    ρ * stationaryFreeSiteFraction ρ σ μ ^ 2 + (σ + 2 * μ) * stationaryFreeSiteFraction ρ σ μ =
      σ + 2 * μ ∧
    siteOccupancy ρ σ μ (stationaryFreeSiteFraction ρ σ μ) 0 = 0 ∧
    (∀ a, HasDerivAt (siteOccupancy ρ σ μ (stationaryFreeSiteFraction ρ σ μ))
      (ρ * stationaryFreeSiteFraction ρ σ μ *
          (1 - siteOccupancy ρ σ μ (stationaryFreeSiteFraction ρ σ μ) a) -
        (σ + μ) * siteOccupancy ρ σ μ (stationaryFreeSiteFraction ρ σ μ) a) a) ∧
    (∀ y : ℝ → ℝ, y 0 = 0 →
      (∀ a, 0 ≤ a → HasDerivAt y
        (ρ * stationaryFreeSiteFraction ρ σ μ * (1 - y a) - (σ + μ) * y a) a) →
      ∀ a, 0 ≤ a → y a = siteOccupancy ρ σ μ (stationaryFreeSiteFraction ρ σ μ) a) ∧
    (∀ a, 0 ≤ a → ctmcTransition (partnerRate 1 ρ σ μ (stationaryFreeSiteFraction ρ σ μ)) a 0 1 =
      siteOccupancy ρ σ μ (stationaryFreeSiteFraction ρ σ μ) a) ∧
    (∀ a, 0 ≤ a → ∀ k : Fin (n + 1),
      ctmcTransition (partnerRate n ρ σ μ (stationaryFreeSiteFraction ρ σ μ)) a 0 k =
        (n.choose k : ℝ) * siteOccupancy ρ σ μ (stationaryFreeSiteFraction ρ σ μ) a ^ (k : ℕ) *
          (1 - siteOccupancy ρ σ μ (stationaryFreeSiteFraction ρ σ μ) a) ^ (n - k)) ∧
    (∀ a, 0 ≤ a → ∑ k : Fin (n + 1), (k : ℝ) *
        ctmcTransition (partnerRate n ρ σ μ (stationaryFreeSiteFraction ρ σ μ)) a 0 k =
      n * siteOccupancy ρ σ μ (stationaryFreeSiteFraction ρ σ μ) a) ∧
    (∀ k : Fin (n + 1), ∫ a in Ioi 0, μ * exp (-μ * a) *
        ctmcTransition (partnerRate n ρ σ μ (stationaryFreeSiteFraction ρ σ μ)) a 0 k =
      stationaryDegreeDist n ρ σ μ k) ∧
    (∀ k, 0 ≤ stationaryDegreeDist n ρ σ μ k) ∧
    ∑ k ∈ range (n + 1), stationaryDegreeDist n ρ σ μ k = 1 ∧
    freeSiteFraction n (fun k : Fin (n + 1) => stationaryDegreeDist n ρ σ μ k) =
      stationaryFreeSiteFraction ρ σ μ ∧
    populationField n ρ σ μ (fun k : Fin (n + 1) => stationaryDegreeDist n ρ σ μ k) = 0 ∧
    (∀ x : Fin (n + 1) → ℝ, (∀ k, 0 ≤ x k) → ∑ k, x k = 1 → populationField n ρ σ μ x = 0 →
      x = fun k : Fin (n + 1) => stationaryDegreeDist n ρ σ μ k) ∧
    (∀ k, 1 ≤ k → newPartnerDegreeDist n ρ σ μ k =
      ((n : ℝ) - k + 1) * stationaryDegreeDist n ρ σ μ (k - 1) /
        (n * stationaryFreeSiteFraction ρ σ μ)) ∧
    (∀ k, 0 ≤ newPartnerDegreeDist n ρ σ μ k) ∧
    ∑ k ∈ range (n + 1), newPartnerDegreeDist n ρ σ μ k = 1 ∧
    (∀ k, partnershipEndDegreeDist n ρ σ μ k =
      k * stationaryDegreeDist n ρ σ μ k / (n * (1 - stationaryFreeSiteFraction ρ σ μ))) ∧
    (∀ k, 0 ≤ partnershipEndDegreeDist n ρ σ μ k) ∧
    ∑ k ∈ range (n + 1), partnershipEndDegreeDist n ρ σ μ k = 1 := by
  have hn0 : n ≠ 0 := by omega
  have hs : 0 < σ + 2 * μ := by linarith
  obtain ⟨hFb0, hFb1, hq⟩ := stationaryFreeSiteFraction_spec hρ hs
  have hc := rate_pos hρ hσ hμ
  have hclosed : ∀ x : ℝ → Fin (n + 1) → ℝ,
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (populationField n ρ σ μ (x t)) (Ici 0) t) →
      ∑ k, x 0 k = 1 →
      ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s => freeSiteFraction n (x s))
        (μ + (σ + μ) * (1 - freeSiteFraction n (x t)) - ρ * freeSiteFraction n (x t) ^ 2 -
          μ * freeSiteFraction n (x t)) (Ici 0) t := by
    intro x hx h0 t ht
    have h := hasDerivWithinAt_freeSiteFraction hn0 (hx t ht)
    rw [sum_eq_one_of_solution hx h0 t ht] at h
    exact h.congr_deriv (by ring)
  refine ⟨fun F hF => isRateMatrix_partnerRate hρ.le hF (by linarith), hclosed,
    fun x hx hx0 hx1 => ?_, hFb0, hFb1, hq, siteOccupancy_zero,
    fun a => hasDerivAt_siteOccupancy hc.ne' a,
    fun y h0 hy a ha => eq_siteOccupancy hc.ne' h0 hy ha, fun a _ => ?_, fun a _ k => ?_,
    fun a _ => ?_, integral_ctmcTransition_stationary hρ hσ hμ,
    stationaryDegreeDist_nonneg hρ hσ hμ,
    sum_stationaryDegreeDist hρ hσ hμ, freeSiteFraction_stationary hρ hσ hμ hn0,
    populationField_stationary hρ hσ hμ hn0,
    fun x hx0 hx1 hx => eq_stationary_of_populationField_eq_zero hρ hσ hμ hn0 hx0 hx1 hx,
    fun k hk => newPartnerDegreeDist_eq hρ hσ hμ hk, newPartnerDegreeDist_nonneg hρ hσ hμ hn0,
    sum_newPartnerDegreeDist hρ hσ hμ hn0, partnershipEndDegreeDist_eq hρ hσ hμ,
    partnershipEndDegreeDist_nonneg hρ hσ hμ hn0, sum_partnershipEndDegreeDist hρ hσ hμ hn0⟩
  · exact tendsto_of_closedEquation hs hρ hFb0 hq
      (fun t ht => (hclosed x hx hx1 t ht).congr_deriv (by ring)) (freeSiteFraction_nonneg hx0)
  · rw [ctmcTransition_partnerRate hc.ne' a 1]
    simp [binomWeight]
  · rw [ctmcTransition_partnerRate hc.ne' a k]
    rfl
  · simp_rw [ctmcTransition_partnerRate hc.ne' a]
    rw [Fin.sum_univ_eq_sum_range (fun k => (k : ℝ) *
      binomWeight n (siteOccupancy ρ σ μ (stationaryFreeSiteFraction ρ σ μ) a) k) (n + 1),
      sum_mul_binomWeight]

end Domains.Biology.Epidemiology.BindingSitePartnershipNetwork
