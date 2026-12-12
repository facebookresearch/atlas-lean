/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

/-!
# Resource allocation for epidemic control across SIS sub-populations

For `n` independent sub-populations whose infected fractions obey
`dIᵢ/dt = βᵢ Iᵢ (1 - Iᵢ) - Iᵢ - ηᵢ min (Iᵢ, γᵢ)` with time scaled so that the untreated recovery
rate is `1`, Dangerfield, Vyska and Gilligan show that a limited budget should saturate a subset
of sub-populations instead of being spread over all of them, and that the subset can be chosen by
a knapsack approximation.

This module states the algebraic skeleton of that argument: the untreated and fully treated
endemic levels, the attracting equilibrium under constant treatment, the budget share at which a
sub-population saturates, the concavity that forbids spreading the budget, and the interior
critical point of the objective with the sign that rules it out as a minimum.

## Main definitions

* `Params`: one sub-population's transmission rate, treatment rate, size and per-host cost.
* `untreatedEndemic`, `treatedEndemic`: the levels `C₀ = 1 - 1/β` and `C_T = 1 - (1+η)/β`.
* `unsaturatedEquilibrium`: the attracting equilibrium `½(C₀ + √(C₀² - 4ηγ/β))`.
* `saturatingCost`: the minimal saturating treated fraction in the bistable regime.
* `knapsackValue`, `knapsackWeight`: the hosts saved by saturating a sub-population and its cost.

## Main results

* `unsaturatedEquilibrium_isRoot`: that equilibrium is a zero of the constant-treatment field.
* `untreatedEndemic_sub_treatedEndemic`: `C₀ - C_T = η/β`, the hosts saved per host treated.
* `treatedEndemic_lt_half_iff`: the bistability condition `η > (β-1)/2` is `C_T < C₀/2`.
* `concaveOn_unsaturatedEquilibrium`: the unsaturated burden is concave in the budget share.
* `saturatingCost_le`, `saturatingCost_eq_max_iff`: the bistable saturating cost is largest at
  `I₀ = C₀/2`.
* `not_posSemidef_of_diag_neg`: a Hessian with a negative diagonal entry is not positive
  semidefinite, so the interior critical point is not a local minimum.

## References

* C. E. Dangerfield, M. Vyska and C. A. Gilligan, "Resource allocation for epidemic control
  across multiple sub-populations", Bulletin of Mathematical Biology 81 (2019) 1731–1759,
  Eqs. (1)–(3) and (8)–(25) and Appendix A.
-/

open Real

namespace Domains.Biology.Epidemiology.ResourceAllocationSIS

/-- One sub-population: transmission rate `beta`, extra recovery rate `eta` under treatment,
host count `size` and per-host treatment cost `cost`, with time scaled so that the untreated
recovery rate is `1`.

Source: C. E. Dangerfield, M. Vyska and C. A. Gilligan, "Resource allocation for epidemic control
across multiple sub-populations", Bulletin of Mathematical Biology 81 (2019) 1731–1759, Eq. (1)
and Sect. 2. -/
structure Params where
  /-- Transmission rate, larger than the scaled recovery rate `1`. -/
  beta : ℝ
  /-- Extra recovery rate provided by treatment. -/
  eta : ℝ
  /-- Number of hosts. -/
  size : ℝ
  /-- Treatment cost per host. -/
  cost : ℝ

/-- The sub-population is admissible when `β > 1`, `η > 0` and the size and cost are positive.

Source: C. E. Dangerfield, M. Vyska and C. A. Gilligan, Bulletin of Mathematical Biology 81
(2019) 1731–1759, Sect. 2. -/
structure Params.Admissible (p : Params) : Prop where
  /-- Transmission exceeds the scaled recovery rate. -/
  one_lt_beta : 1 < p.beta
  /-- Treatment adds recovery. -/
  eta_pos : 0 < p.eta
  /-- The sub-population is nonempty. -/
  size_pos : 0 < p.size
  /-- Treating a host costs something. -/
  cost_pos : 0 < p.cost

/-- The untreated endemic level `C₀ = 1 - 1/β`.

Source: C. E. Dangerfield, M. Vyska and C. A. Gilligan, Bulletin of Mathematical Biology 81
(2019) 1731–1759, Eq. (2). -/
noncomputable def untreatedEndemic (p : Params) : ℝ := 1 - 1 / p.beta

/-- The fully treated endemic level `C_T = 1 - (1+η)/β`.

Source: C. E. Dangerfield, M. Vyska and C. A. Gilligan, Bulletin of Mathematical Biology 81
(2019) 1731–1759, Eq. (2). -/
noncomputable def treatedEndemic (p : Params) : ℝ := 1 - (1 + p.eta) / p.beta

/-- The right-hand side `β I (1 - I) - I - η min (I, γ)` of the treated SIS equation.

Source: C. E. Dangerfield, M. Vyska and C. A. Gilligan, Bulletin of Mathematical Biology 81
(2019) 1731–1759, Eq. (1). -/
noncomputable def field (p : Params) (gamma I : ℝ) : ℝ :=
  p.beta * I * (1 - I) - I - p.eta * min I gamma

/-- The attracting equilibrium `½(C₀ + √(C₀² - 4ηγ/β))` of the treated equation while the
treated fraction `γ` is below the prevalence.

Source: C. E. Dangerfield, M. Vyska and C. A. Gilligan, Bulletin of Mathematical Biology 81
(2019) 1731–1759, Eq. (3). -/
noncomputable def unsaturatedEquilibrium (p : Params) (gamma : ℝ) : ℝ :=
  (untreatedEndemic p + √(untreatedEndemic p ^ 2 - 4 * p.eta * gamma / p.beta)) / 2

/-- The treated fraction `(β/η) I₀ (C₀ - I₀)` that makes the initial prevalence `I₀` an
equilibrium, which in the bistable regime is the minimal saturating treatment for
`C_T < I₀ ≤ C₀/2`; at `I₀ > C₀/2` the minimal saturating treatment is its value at `C₀/2`, namely
`β C₀²/(4η)`.

Source: C. E. Dangerfield, M. Vyska and C. A. Gilligan, Bulletin of Mathematical Biology 81
(2019) 1731–1759, Eqs. (8)–(9). -/
noncomputable def saturatingCost (p : Params) (I₀ : ℝ) : ℝ :=
  p.beta / p.eta * I₀ * (untreatedEndemic p - I₀)

/-- The hosts saved by saturating the sub-population, `(C₀ - C_T) N`: the value of the knapsack
item.

Source: C. E. Dangerfield, M. Vyska and C. A. Gilligan, Bulletin of Mathematical Biology 81
(2019) 1731–1759, Eq. (25). -/
noncomputable def knapsackValue (p : Params) : ℝ :=
  (untreatedEndemic p - treatedEndemic p) * p.size

/-- The budget needed to saturate the sub-population, `k γ_C N`: the weight of the knapsack item.

Source: C. E. Dangerfield, M. Vyska and C. A. Gilligan, Bulletin of Mathematical Biology 81
(2019) 1731–1759, Eq. (25). -/
noncomputable def knapsackWeight (p : Params) (gammaC : ℝ) : ℝ :=
  p.cost * gammaC * p.size

/-- **The unsaturated equilibrium is an equilibrium.** While the prevalence stays above the
treated fraction `γ`, the field is `β I (1 - I) - I - η γ`, and `unsaturatedEquilibrium` is its
larger zero whenever the discriminant is nonnegative.

Source: C. E. Dangerfield, M. Vyska and C. A. Gilligan, Bulletin of Mathematical Biology 81
(2019) 1731–1759, Eq. (3). -/
theorem unsaturatedEquilibrium_isRoot {p : Params} (hp : p.Admissible) {gamma : ℝ}
    (hd : 0 ≤ untreatedEndemic p ^ 2 - 4 * p.eta * gamma / p.beta) :
    letI I := unsaturatedEquilibrium p gamma
    p.beta * I * (1 - I) - I - p.eta * gamma = 0 := by
  have hβ : p.beta ≠ 0 := (lt_trans zero_lt_one hp.one_lt_beta).ne'
  set C := untreatedEndemic p with hC
  set s := √(C ^ 2 - 4 * p.eta * gamma / p.beta) with hs
  have hsq : s ^ 2 = C ^ 2 - 4 * p.eta * gamma / p.beta := Real.sq_sqrt hd
  have hCβ : p.beta * C = p.beta - 1 := by
    rw [hC, untreatedEndemic]
    field_simp
  have h4 : p.beta * (4 * p.eta * gamma / p.beta) = 4 * p.eta * gamma := by
    field_simp
  have hdiff : s ^ 2 - C ^ 2 = -(4 * p.eta * gamma / p.beta) := by rw [hsq]; ring
  have hzero : p.beta - 1 - p.beta * C = 0 := by rw [hCβ]; ring
  change p.beta * ((C + s) / 2) * (1 - (C + s) / 2) - (C + s) / 2 - p.eta * gamma = 0
  have key : p.beta * ((C + s) / 2) * (1 - (C + s) / 2) - (C + s) / 2 - p.eta * gamma
      = (p.beta - 1 - p.beta * C) * (C + s) / 2
        - p.beta * (s ^ 2 - C ^ 2) / 4 - p.eta * gamma := by ring
  rw [key, hzero, hdiff]
  field_simp
  ring

/-- **Hosts saved by saturating.** `C₀ - C_T = η/β`.

Source: C. E. Dangerfield, M. Vyska and C. A. Gilligan, Bulletin of Mathematical Biology 81
(2019) 1731–1759, Eq. (2). -/
theorem untreatedEndemic_sub_treatedEndemic (p : Params) :
    untreatedEndemic p - treatedEndemic p = p.eta / p.beta := by
  rw [untreatedEndemic, treatedEndemic]
  ring

/-- **The bistability condition.** For an admissible sub-population, `η > (β - 1)/2` holds exactly
when the fully treated level lies below half the untreated level, `C_T < C₀/2`.

Derived here: the source states the bistability condition as `η > (β - 1)/2` and uses the
threshold `C₀/2` separately; their equivalence is proved here.

Source: C. E. Dangerfield, M. Vyska and C. A. Gilligan, Bulletin of Mathematical Biology 81
(2019) 1731–1759, Sect. 3.1 and Eq. (8). -/
theorem treatedEndemic_lt_half_iff {p : Params} (hp : p.Admissible) :
    treatedEndemic p < untreatedEndemic p / 2 ↔ (p.beta - 1) / 2 < p.eta := by
  have hβ : 0 < p.beta := lt_trans zero_lt_one hp.one_lt_beta
  have h2β : (0 : ℝ) < p.beta * 2 := by positivity
  rw [treatedEndemic, untreatedEndemic,
    show (1 : ℝ) - (1 + p.eta) / p.beta = (p.beta - 1 - p.eta) / p.beta by
      field_simp
      ring,
    show (1 : ℝ) - 1 / p.beta = (p.beta - 1) / p.beta by field_simp,
    div_div, div_lt_div_iff₀ hβ h2β]
  constructor <;> intro h <;> nlinarith [h, hβ, hp.eta_pos]

/-- **Spreading the budget is never optimal.** The unsaturated burden
`½ N (C₀ + √(C₀² - c x))` is a concave function of the budget share `x` on the set where the
discriminant is nonnegative, for every `c ≥ 0` and `N ≥ 0`.

Derived here: the source argues from the concavity of the square root (Appendix A); this states
that concavity for the burden itself.

Source: C. E. Dangerfield, M. Vyska and C. A. Gilligan, Bulletin of Mathematical Biology 81
(2019) 1731–1759, Sect. 3.2 and Appendix A. -/
theorem concaveOn_unsaturatedEquilibrium {C c N : ℝ} (hN : 0 ≤ N) :
    ConcaveOn ℝ {x : ℝ | 0 ≤ C ^ 2 - c * x} (fun x => N * (C + √(C ^ 2 - c * x)) / 2) := by
  have hmix : ∀ x y a b : ℝ, a + b = 1 →
      C ^ 2 - c * (a * x + b * y) = a * (C ^ 2 - c * x) + b * (C ^ 2 - c * y) := by
    intro x y a b hab
    nlinarith [hab]
  have hconv : Convex ℝ {x : ℝ | 0 ≤ C ^ 2 - c * x} := by
    refine fun x hx y hy a b ha hb hab => ?_
    have hax : 0 ≤ C ^ 2 - c * x := hx
    have hay : 0 ≤ C ^ 2 - c * y := hy
    change 0 ≤ C ^ 2 - c * (a • x + b • y)
    simp only [smul_eq_mul]
    rw [hmix x y a b hab]
    positivity
  refine ⟨hconv, fun x hx y hy a b ha hb hab => ?_⟩
  have hax : 0 ≤ C ^ 2 - c * x := hx
  have hay : 0 ≤ C ^ 2 - c * y := hy
  have hs : a * √(C ^ 2 - c * x) + b * √(C ^ 2 - c * y) ≤ √(C ^ 2 - c * (a * x + b * y)) := by
    by_cases hne : C ^ 2 - c * x = C ^ 2 - c * y
    · have hval : C ^ 2 - c * (a * x + b * y) = C ^ 2 - c * x := by
        rw [hmix x y a b hab, ← hne, ← add_mul, hab, one_mul]
      rw [hval, ← hne, ← add_mul, hab, one_mul]
    · rcases eq_or_lt_of_le ha with rfl | ha'
      · rw [zero_add] at hab
        subst hab
        simp
      rcases eq_or_lt_of_le hb with rfl | hb'
      · rw [add_zero] at hab
        subst hab
        simp
      have := Real.strictConcaveOn_sqrt.2 (Set.mem_Ici.mpr hax) (Set.mem_Ici.mpr hay) hne ha' hb'
        hab
      simp only [smul_eq_mul] at this
      rw [hmix x y a b hab]
      exact this.le
  simp only [smul_eq_mul]
  have e1 : a * (N * (C + √(C ^ 2 - c * x)) / 2) + b * (N * (C + √(C ^ 2 - c * y)) / 2)
      = N / 2 * ((a + b) * C + (a * √(C ^ 2 - c * x) + b * √(C ^ 2 - c * y))) := by ring
  have e2 : N * (C + √(C ^ 2 - c * (a * x + b * y))) / 2
      = N / 2 * (C + √(C ^ 2 - c * (a * x + b * y))) := by ring
  rw [e1, e2, hab, one_mul]
  exact mul_le_mul_of_nonneg_left (by linarith [hs]) (by positivity)

/-- **The saturating cost is largest at half the untreated level.** For every initial prevalence
`I₀`, `saturatingCost p I₀ ≤ β C₀²/(4η)`, with equality exactly at `I₀ = C₀/2`.

Source: C. E. Dangerfield, M. Vyska and C. A. Gilligan, Bulletin of Mathematical Biology 81
(2019) 1731–1759, Eqs. (8)–(9). -/
theorem saturatingCost_le {p : Params} (hp : p.Admissible) (I₀ : ℝ) :
    saturatingCost p I₀ ≤ p.beta * untreatedEndemic p ^ 2 / (4 * p.eta) := by
  have hβ : 0 < p.beta := lt_trans zero_lt_one hp.one_lt_beta
  have hη := hp.eta_pos
  rw [saturatingCost, le_div_iff₀ (by positivity : (0:ℝ) < 4 * p.eta)]
  have hclear : p.beta / p.eta * I₀ * (untreatedEndemic p - I₀) * (4 * p.eta)
      = 4 * p.beta * (I₀ * (untreatedEndemic p - I₀)) := by
    field_simp
  rw [hclear]
  nlinarith [mul_nonneg hβ.le (sq_nonneg (2 * I₀ - untreatedEndemic p))]


/-- Equality in `saturatingCost_le` holds exactly at `I₀ = C₀/2`.

Source: C. E. Dangerfield, M. Vyska and C. A. Gilligan, Bulletin of Mathematical Biology 81
(2019) 1731–1759, Eqs. (8)–(9). -/
theorem saturatingCost_eq_max_iff {p : Params} (hp : p.Admissible) (I₀ : ℝ) :
    saturatingCost p I₀ = p.beta * untreatedEndemic p ^ 2 / (4 * p.eta) ↔
      I₀ = untreatedEndemic p / 2 := by
  have hβ : 0 < p.beta := lt_trans zero_lt_one hp.one_lt_beta
  have hη := hp.eta_pos
  rw [saturatingCost]
  constructor
  · intro h
    have h' : 4 * p.beta * (I₀ * (untreatedEndemic p - I₀)) = p.beta * untreatedEndemic p ^ 2 := by
      field_simp at h
      nlinarith [h]
    have key : p.beta * (2 * I₀ - untreatedEndemic p) ^ 2 = 0 := by nlinarith [h']
    have hsq : (2 * I₀ - untreatedEndemic p) ^ 2 = 0 := by
      rcases mul_eq_zero.mp key with h0 | h0
      · exact absurd h0 hβ.ne'
      · exact h0
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq
    linarith
  · rintro rfl
    field_simp
    ring

/-- **A critical point with a negative Hessian diagonal entry is not a local minimum.** A real
symmetric matrix with a negative diagonal entry is not positive semidefinite, since its quadratic
form is negative on the corresponding basis vector.

Derived here: the source argues that the interior critical point `x⋆` of Eq. (12) is not a
minimum because the matrix of second derivatives of Eq. (16) has a negative eigenvalue; this is
the matrix fact behind that step, applied to a negative diagonal entry.

Source: C. E. Dangerfield, M. Vyska and C. A. Gilligan, Bulletin of Mathematical Biology 81
(2019) 1731–1759, Eqs. (12)–(17). -/
theorem not_posSemidef_of_diag_neg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {i : Fin n}
    (hi : M i i < 0) : ¬ M.PosSemidef := fun h => absurd h.diag_nonneg (not_le.mpr hi)

/-- **The interior critical point exhausts the budget.** With `a i` and `b i` as in Eqs. (13)
and (14), the shares `x⋆ i = a i - b i (∑ a - 1)/∑ b` sum to `1` whenever `∑ b ≠ 0`.

Source: C. E. Dangerfield, M. Vyska and C. A. Gilligan, Bulletin of Mathematical Biology 81
(2019) 1731–1759, Eq. (12). -/
theorem sum_interiorCritical {n : ℕ} (a b : Fin n → ℝ) (hb : ∑ j, b j ≠ 0) :
    ∑ i, (a i - b i * ((∑ j, a j) - 1) / ∑ j, b j) = 1 := by
  simp only [div_eq_mul_inv, Finset.sum_sub_distrib, ← Finset.sum_mul]
  field_simp
  ring

end Domains.Biology.Epidemiology.ResourceAllocationSIS
