/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.HouseholdReproductionNumber
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Inequalities among household reproduction numbers

The households epidemic model and the competing reproduction numbers attached to it: the
household reproduction number `R*`, the basic reproduction number `R₀`, the individual
reproduction numbers `R_I`, `R_HI` and `R₂`, and the vaccination-associated `R_V`. All six share
the threshold value `1`, and away from it they are universally ordered.

A population is partitioned into households of sizes `1, …, nH`, the largest size being present.
A single-household epidemic started by one case is described by the lists of whom each member
would infect: `Lists j` is such a list system in a household of size `j + 1`, `ball` grows the
set of cases reachable from the initial case while avoiding the vaccinated members, and
`generation` splits the cases by rank generation. The law of a household's lists is a product
over its members and does not change when they are relabelled, as in the source's model.
Averaging over that law gives the mean generation sizes `μ⁽ⁿ⁾ₖ`, and averaging those over the
size-biased household size distribution `πₙ` gives the `μₖ` from which every reproduction number
here is built.

`R*` and `R₀` are those of `Domains.Biology.Epidemiology.HouseholdReproductionNumber` for the
weights `μₖ`: `R*` is `householdR`, and `R₀` is the unique positive root of the characteristic
equation of `existsUnique_root_eq_spectralRadius`, which is the spectral radius of the household
matrix. `R_I`, `R_HI` and `R₂` are the roots of `gI`, `gHI` and `g2`, which assume different mean
within-household generation sizes, and `R_V` is built from the critical coverage of a perfect
vaccine given to individuals at random.

The page's two further theorem blocks — the growth-rate-based estimate `R_r`, which needs the
real-time infectivity profile, and the households–workplaces model — are not stated here.

## References

Frank Ball, Lorenzo Pellis and Pieter Trapman, "Reproduction numbers for epidemic models with
households and other social structures II: comparisons and implications for vaccination",
arXiv:1410.4469v2; published as Mathematical Biosciences 274 (2016), 108–139,
https://doi.org/10.1016/j.mbs.2016.01.006. Section and result numbers cited in this file are
those of arXiv:1410.4469v2.
-/

@[expose] public section

namespace WantedExt.Biology.HouseholdReproductionNumberOrderingWanted

open Finset

section Household

variable {j : ℕ}

/-- The infection lists of a household of size `j + 1`, whose members are `0, …, j` and whose
initial case is `0`: `g a b` says that `b` is on `a`'s list of attempted infections, so that `b`
is infected if `a` is infected and `b` is still susceptible.

Source: Ball, Pellis and Trapman, arXiv:1410.4469v2, Section 2.1. -/
abbrev Lists (j : ℕ) := Fin (j + 1) → Fin (j + 1) → Bool

/-- The members infected within `k` links of the initial case `0` of a household with infection
lists `g`, when the members of `A` have been vaccinated with a perfect vaccine and so are never
infected.

Source: Ball, Pellis and Trapman, arXiv:1410.4469v2, Section 2.1, the chains of directed edges
of the epidemic graph, and Section 2.7, the perfect vaccine. -/
def ball (g : Lists j) (A : Finset (Fin (j + 1))) : ℕ → Finset (Fin (j + 1))
  | 0 => {0}
  | k + 1 => ball g A k ∪ (ball g A k).biUnion fun a =>
      univ.filter fun b => g a b = true ∧ b ∉ A

/-- The members a household epidemic with infection lists `g` infects, the initial case included,
when the members of `A` are vaccinated: no chain is longer than the number of members.

Source: Ball, Pellis and Trapman, arXiv:1410.4469v2, Section 2.1. -/
def infectedSet (g : Lists j) (A : Finset (Fin (j + 1))) : Finset (Fin (j + 1)) :=
  ball g A j

/-- The members of rank generation `k` of the household epidemic with infection lists `g` and no
vaccination: those at chain distance exactly `k` from the initial case.

Source: Ball, Pellis and Trapman, arXiv:1410.4469v2, Section 2.1, the rank generation numbers. -/
def generation (g : Lists j) : ℕ → Finset (Fin (j + 1))
  | 0 => {0}
  | k + 1 => ball g ∅ (k + 1) \ ball g ∅ k

/-- `μ⁽ⁿ⁾ₖ`, the mean size of rank generation `k` in a household of size `j + 1` whose infection
lists have law `P`.

Source: Ball, Pellis and Trapman, arXiv:1410.4469v2, Section 2.1. -/
noncomputable def meanGen (P : Lists j → ℝ) (k : ℕ) : ℝ :=
  ∑ g : Lists j, P g * ((generation g k).card : ℝ)

/-- `μ⁽ⁿ⁾_H`, the mean number of secondary cases of a household of size `j + 1` whose infection
lists have law `P`: the mean size of the household epidemic, the initial case excluded.

Source: Ball, Pellis and Trapman, arXiv:1410.4469v2, Section 2.1, equation (2.3). -/
noncomputable def meanLocal (P : Lists j → ℝ) : ℝ :=
  ∑ k ∈ Icc 1 j, meanGen P k

/-- `μ⁽ⁿ⁾_H(p)`, the mean number of secondary cases of a household of size `j + 1` whose
infection lists have law `P`, when every member other than the initial case is vaccinated with a
perfect vaccine independently with probability `p`, on the same realisation of the lists.

Source: Ball, Pellis and Trapman, arXiv:1410.4469v2, Section 2.7, and the proof of
Theorem 1 (b). -/
noncomputable def meanLocalVacc (P : Lists j → ℝ) (p : ℝ) : ℝ :=
  ∑ g : Lists j, P g * ∑ A ∈ (univ.erase (0 : Fin (j + 1))).powerset,
    p ^ A.card * (1 - p) ^ (j - A.card) * (((infectedSet g A).erase 0).card : ℝ)

end Household

/-- A households model: the largest household size `nH`, the proportions `prop j` of households
of size `j + 1`, the law `epi j` of the infection lists of a household of size `j + 1`, and the
mean number `μG` of global contacts made by a typical infective.

Source: Ball, Pellis and Trapman, arXiv:1410.4469v2, Section 2.1. -/
structure Households where
  /-- The size of the largest household in the population. -/
  nH : ℕ
  /-- The proportion of households whose size is `j + 1`. -/
  prop : Fin nH → ℝ
  /-- The law of the infection lists of a household of size `j + 1`. -/
  epi : (j : Fin nH) → Lists (j : ℕ) → ℝ
  /-- The mean number of global contacts made by a typical infective. -/
  μG : ℝ

namespace Households

variable (H : Households)

/-- `πₙ`, the probability that an individual chosen uniformly at random lives in a household of
size `j + 1`: the size-biased household size distribution.

Source: Ball, Pellis and Trapman, arXiv:1410.4469v2, Section 2.1, equation (2.1). -/
noncomputable def sizeBias (j : Fin H.nH) : ℝ :=
  ((j : ℕ) + 1) * H.prop j / ∑ i : Fin H.nH, ((i : ℕ) + 1) * H.prop i

/-- `μₖ`, the mean size of rank generation `k` of a typical single-household epidemic, averaged
over the size-biased household size distribution.

Source: Ball, Pellis and Trapman, arXiv:1410.4469v2, Section 2.1, equation (2.2). -/
noncomputable def meanGenPop (k : ℕ) : ℝ :=
  ∑ j : Fin H.nH, H.sizeBias j * meanGen (H.epi j) k

/-- `μ_H`, the mean number of secondary cases of a typical single-household epidemic.

Source: Ball, Pellis and Trapman, arXiv:1410.4469v2, Section 2.1, equation (2.3). -/
noncomputable def muH : ℝ :=
  ∑ k ∈ Ico 1 H.nH, H.meanGenPop k

/-- `μ⁽ⁿ⁾_H` for the household size `j + 1`.

Source: Ball, Pellis and Trapman, arXiv:1410.4469v2, Section 2.1. -/
noncomputable def muHOfSize (j : Fin H.nH) : ℝ := meanLocal (H.epi j)

/-- `μ⁽ⁿ⁾₁` for the household size `j + 1`: the mean size of the first within-household
generation.

Source: Ball, Pellis and Trapman, arXiv:1410.4469v2, Section 2.1. -/
noncomputable def mu1OfSize (j : Fin H.nH) : ℝ := meanGen (H.epi j) 1

/-- `μ_H(p)`, the mean number of secondary cases of a typical single-household epidemic when
individuals are vaccinated at random with coverage `p` and a perfect vaccine.

Source: Ball, Pellis and Trapman, arXiv:1410.4469v2, Section 2.7. -/
noncomputable def muHVacc (p : ℝ) : ℝ :=
  ∑ j : Fin H.nH, H.sizeBias j * meanLocalVacc (H.epi j) p

/-- The household reproduction number `R*`: the mean number of households one infected household
infects in an otherwise susceptible population. It is the `householdR` of
`Domains.Biology.Epidemiology.HouseholdReproductionNumber` for the weights `μₖ`, that is
`μ_G ∑_{k < nH} μₖ`, which is the source's `μ_G (1 + μ_H)` because `μ₀ = 1`.

Source: Ball, Pellis and Trapman, arXiv:1410.4469v2, Section 2.3, equation (2.6). -/
noncomputable def Rstar : ℝ :=
  Domains.Biology.Epidemiology.HouseholdReproductionNumber.householdR H.μG
    fun i : Fin H.nH => H.meanGenPop i

/-- `R*` after vaccinating a fraction `p` of individuals at random with a perfect vaccine: both
the global contacts and the within-household spread are reduced.

Source: Ball, Pellis and Trapman, arXiv:1410.4469v2, Section 2.7. -/
noncomputable def RstarVacc (p : ℝ) : ℝ := (1 - p) * H.μG * (1 + H.muHVacc p)

/-- `g_I`, whose unique positive root is the individual reproduction number `R_I`, the dominant
eigenvalue of the next-generation matrix that attributes every secondary household case to the
primary case.

Source: Ball, Pellis and Trapman, arXiv:1410.4469v2, Section 2.4, equation (2.7). -/
noncomputable def gI (lam : ℝ) : ℝ := 1 - H.μG / lam - H.muH * H.μG / lam ^ 2

/-- `a⁽ⁿ⁾ = μ⁽ⁿ⁾_H / (1 + μ⁽ⁿ⁾_H)`, the mean number of secondary cases each member of a
household of size `j + 1` produces when all the household's cases are shared out evenly.

Source: Ball, Pellis and Trapman, arXiv:1410.4469v2, Section 2.5. -/
noncomputable def aOfSize (j : Fin H.nH) : ℝ := H.muHOfSize j / (1 + H.muHOfSize j)

/-- `g_HI`, whose root above `a`, the largest `a⁽ⁿ⁾` over the household sizes that are present,
is the individual reproduction number `R_HI`. The sizes that are absent carry `πₙ = 0` and so do
not contribute.

Source: Ball, Pellis and Trapman, arXiv:1410.4469v2, Section 2.5, equation (2.10). -/
noncomputable def gHI (lam : ℝ) : ℝ :=
  1 - H.μG * ∑ j : Fin H.nH, H.sizeBias j / (lam - H.aOfSize j)

/-- `b⁽ⁿ⁾ = 1 - μ⁽ⁿ⁾₁ / μ⁽ⁿ⁾_H`, the mean number of further secondary cases each secondary case
of a household of size `j + 1` produces when the within-household generations are geometric with
the correct mean household outbreak size.

Source: Ball, Pellis and Trapman, arXiv:1410.4469v2, Section 2.6. -/
noncomputable def bOfSize (j : Fin H.nH) : ℝ := 1 - H.mu1OfSize j / H.muHOfSize j

/-- `g₂`, whose root above `b`, the largest `b⁽ⁿ⁾` over the household sizes of at least two
members that are present and have secondary cases, is the individual reproduction number `R₂`.
The other sizes contribute nothing to the sum.

Source: Ball, Pellis and Trapman, arXiv:1410.4469v2, Section 2.6, equation (2.13). -/
noncomputable def g2 (lam : ℝ) : ℝ :=
  1 - H.μG / lam * (1 + ∑ j ∈ univ.filter fun j : Fin H.nH => 1 ≤ (j : ℕ),
    H.sizeBias j * H.mu1OfSize j / (lam - H.bOfSize j))

/-- The model's standing assumptions: the proportions are a probability distribution, the largest
household size is attained, the infection lists have a law that is a product over independent and
exchangeable members, there are global contacts and secondary cases, and the highly locally
infectious case `μ₁ = μ_H` is excluded once households can hold at least three members.

The independence and exchangeability of the members are what carries the source's comparison of
the later generations with a fresh household epidemic, which its proof of `R₀ > R_HI` and
`R₂ > R_HI` rests on; without them a law that concentrates the household's cases in one late
generation puts `R_HI` above both.

Source: Ball, Pellis and Trapman, arXiv:1410.4469v2, Sections 2.1 and 3, where these are the
standing assumptions of Theorem 1, and Section 8.1 for the role of the symmetry. -/
structure IsValid : Prop where
  /-- The largest household holds at least two members. -/
  two_le_nH : 2 ≤ H.nH
  /-- The household size proportions are nonnegative. -/
  prop_nonneg : ∀ j, 0 ≤ H.prop j
  /-- The household size proportions sum to one. -/
  prop_sum : ∑ j, H.prop j = 1
  /-- Households of the largest size `nH` are present, so that `nH` is the largest size and not
  merely a bound on it. -/
  prop_largest : ∀ j : Fin H.nH, (j : ℕ) + 1 = H.nH → 0 < H.prop j
  /-- The infection lists of each household size have a nonnegative law. -/
  epi_nonneg : ∀ (j : Fin H.nH) (g : Lists (j : ℕ)), 0 ≤ H.epi j g
  /-- The law of the infection lists of each household size is a probability distribution. -/
  epi_sum : ∀ j : Fin H.nH, ∑ g : Lists (j : ℕ), H.epi j g = 1
  /-- The lists of distinct members are independent, so the law of a household's list system is
  a product over its members. In the source's model the individuals' infectivity profiles are
  independent and identically distributed and all infectious contacts are independent, which
  makes the lists of distinct members independent. -/
  epi_indep : ∀ j : Fin H.nH, ∃ q : Fin ((j : ℕ) + 1) → (Fin ((j : ℕ) + 1) → Bool) → ℝ,
    ∀ g : Lists (j : ℕ), H.epi j g = ∏ a, q a (g a)
  /-- Relabelling the members of a household leaves the law of its list system unchanged: the
  members of a household of a given size are exchangeable in the source's model, where they
  share one infectivity law and one within-household contact rate. -/
  epi_symm : ∀ (j : Fin H.nH) (σ : Equiv.Perm (Fin ((j : ℕ) + 1))) (g : Lists (j : ℕ)),
    H.epi j (fun a b => g (σ a) (σ b)) = H.epi j g
  /-- Infectives make global contacts. -/
  muG_pos : 0 < H.μG
  /-- A typical household epidemic has secondary cases. -/
  muH_pos : 0 < H.muH
  /-- The highly locally infectious case is excluded when households can hold three members. -/
  mu1_ne : 3 ≤ H.nH → H.meanGenPop 1 ≠ H.muH

/-- `R₀` is the basic reproduction number of the households model, the asymptotic per-generation
growth factor of the number of infected individuals: the positive root of the characteristic
equation `∑_{k < nH} μ_G μₖ / R^(k+1) = 1`, which is `g₀(R) = 0` in the source's notation. For
the weights `μₖ` this is the equation of
`Domains.Biology.Epidemiology.HouseholdReproductionNumber.existsUnique_root_eq_spectralRadius`,
which gives it a unique positive root, the spectral radius of the household matrix.

Source: Ball, Pellis and Trapman, arXiv:1410.4469v2, Section 2.2, equation (2.5). -/
def IsR0 (R : ℝ) : Prop :=
  0 < R ∧ ∑ i : Fin H.nH, H.μG * H.meanGenPop i / R ^ ((i : ℕ) + 1) = 1

/-- `R_I` is the individual reproduction number that attributes every secondary household case to
the primary case: the unique root of `g_I` in `(0, ∞)`.

Source: Ball, Pellis and Trapman, arXiv:1410.4469v2, Section 2.4. -/
def IsRI (R : ℝ) : Prop := 0 < R ∧ H.gI R = 0

/-- `R_HI` is the individual reproduction number of Goldstein et al. as the source generalises it
to unequal household sizes: the root of `g_HI` above the largest `a⁽ⁿ⁾` over the household sizes
that are present.

Source: Ball, Pellis and Trapman, arXiv:1410.4469v2, Section 2.5. -/
def IsRHI (R : ℝ) : Prop :=
  (∀ j : Fin H.nH, 0 < H.prop j → H.aOfSize j < R) ∧ H.gHI R = 0

/-- `R₂` is the individual reproduction number with geometric within-household generations: the
root of `g₂` above the largest `b⁽ⁿ⁾` over the household sizes of at least two members that are
present and have secondary cases.

Source: Ball, Pellis and Trapman, arXiv:1410.4469v2, Section 2.6. -/
def IsR2 (R : ℝ) : Prop :=
  (∀ j : Fin H.nH, 1 ≤ (j : ℕ) → 0 < H.prop j → 0 < H.muHOfSize j → H.bOfSize j < R) ∧
    H.g2 R = 0

/-- `p` is the critical coverage of a perfect vaccine given to individuals at random: the
fraction that has to be vaccinated to bring `R*` down to `1`.

Source: Ball, Pellis and Trapman, arXiv:1410.4469v2, Section 2.7, equation (2.14). -/
def IsCriticalCoverage (p : ℝ) : Prop := 0 ≤ p ∧ p < 1 ∧ H.RstarVacc p = 1

/-- `R_V` is the perfect-vaccine reproduction number `1 / (1 - p_C)`, with `p_C` the critical
coverage, so that the critical coverage reads `1 - 1 / R_V`; it is `1` when `R* ≤ 1`, where no
vaccination is needed.

Source: Ball, Pellis and Trapman, arXiv:1410.4469v2, Section 2.7. -/
def IsRV (R : ℝ) : Prop :=
  (H.Rstar ≤ 1 → R = 1) ∧ (1 < H.Rstar → ∃ p, H.IsCriticalCoverage p ∧ R = 1 / (1 - p))

end Households

/-- **The household reproduction numbers share the threshold one.** In a households model,
`R* = 1`, `R_I = 1`, `R₀ = 1`, `R₂ = 1` and `R_HI = 1` are equivalent, and they give `R_V = 1`,
which holds by the convention that `R_V` is `1` when `R* ≤ 1`.

The source's Theorem 1 (a) prints `R₂ = 0` in this chain; `g₂(1) = 1 - R*`, so the condition it
means is `R₂ = 1`, which is what is stated here.

Source: Ball, Pellis and Trapman, "Reproduction numbers for epidemic models with households and
other social structures II: comparisons and implications for vaccination", arXiv:1410.4469v2,
published as Mathematical Biosciences 274 (2016), 108–139,
https://doi.org/10.1016/j.mbs.2016.01.006; Section 3, Theorem 1 (a). -/
theorem_wanted Households.threshold (H : Households) (hH : H.IsValid)
    (R0 RI RHI R2 RV : ℝ) (hR0 : H.IsR0 R0) (hRI : H.IsRI RI) (hRHI : H.IsRHI RHI)
    (hR2 : H.IsR2 R2) (hRV : H.IsRV RV) :
    (H.Rstar = 1 ↔ RI = 1) ∧ (H.Rstar = 1 ↔ R0 = 1) ∧ (H.Rstar = 1 ↔ R2 = 1) ∧
      (H.Rstar = 1 ↔ RHI = 1) ∧ (H.Rstar = 1 → RV = 1)

/-- **Ordering of the household reproduction numbers in a growing epidemic.** When `R* > 1`,
`R* > R_I ≥ R_V ≥ R₀ > R_HI > 1` and `R_I ≥ R₂ > R_HI > 1`. The inequalities `R_I ≥ R_V` and
`R_I ≥ R₂` are strict exactly when the largest household holds more than two members, and
`R_V > R₀` happens only when it holds more than three.

The source states that `R_V ≥ R₀` is strict exactly when the largest household holds more than
three members, but its argument for that converse appeals to a member reachable from the initial
case by two or more chains, which not every law of the infection lists provides: a population
whose households each give every member exactly one chain from the initial case has
`μₖ(p) = (1 - p)^k μₖ` and hence `R_V = R₀` however large the households are. Only the direction
that holds for every law is stated here.

Source: Ball, Pellis and Trapman, "Reproduction numbers for epidemic models with households and
other social structures II: comparisons and implications for vaccination", arXiv:1410.4469v2,
published as Mathematical Biosciences 274 (2016), 108–139,
https://doi.org/10.1016/j.mbs.2016.01.006; Section 3, Theorem 1 (b), and Section 7.1. -/
theorem_wanted Households.ordering_of_growing (H : Households) (hH : H.IsValid)
    (R0 RI RHI R2 RV : ℝ) (hR0 : H.IsR0 R0) (hRI : H.IsRI RI) (hRHI : H.IsRHI RHI)
    (hR2 : H.IsR2 R2) (hRV : H.IsRV RV) (hgrow : 1 < H.Rstar) :
    RI < H.Rstar ∧ RV ≤ RI ∧ R0 ≤ RV ∧ RHI < R0 ∧ 1 < RHI ∧ R2 ≤ RI ∧ RHI < R2 ∧
      (RV < RI ↔ 2 < H.nH) ∧ (R2 < RI ↔ 2 < H.nH) ∧ (R0 < RV → 3 < H.nH)

/-- **Ordering of the household reproduction numbers in a declining epidemic.** When `R* < 1`,
`R* < R_I ≤ R₀ < R_HI < 1` and `R_I ≤ R₂ < R_HI < 1`. The inequalities `R_I ≤ R₀` and
`R_I ≤ R₂` are strict exactly when the largest household holds more than two members.

Source: Ball, Pellis and Trapman, "Reproduction numbers for epidemic models with households and
other social structures II: comparisons and implications for vaccination", arXiv:1410.4469v2,
published as Mathematical Biosciences 274 (2016), 108–139,
https://doi.org/10.1016/j.mbs.2016.01.006; Section 3, Theorem 1 (b). -/
theorem_wanted Households.ordering_of_declining (H : Households) (hH : H.IsValid)
    (R0 RI RHI R2 : ℝ) (hR0 : H.IsR0 R0) (hRI : H.IsRI RI) (hRHI : H.IsRHI RHI)
    (hR2 : H.IsR2 R2) (hdecline : H.Rstar < 1) :
    H.Rstar < RI ∧ RI ≤ R0 ∧ R0 < RHI ∧ RHI < 1 ∧ RI ≤ R2 ∧ R2 < RHI ∧
      (RI < R0 ↔ 2 < H.nH) ∧ (RI < R2 ↔ 2 < H.nH)

end WantedExt.Biology.HouseholdReproductionNumberOrderingWanted
