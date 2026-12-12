/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The two-parameter reduction of sampled birth–death tree densities

A birth–death process with birth rate `λ > 0`, death rate `μ ≥ 0`, started from one lineage
and stopped after time `t₀`, in which each extant individual is sampled independently with
probability `ρ ∈ (0,1]`. With `r = λ − μ`, T. Stadler and M. Steel write the probabilities
that a lineage has one, respectively at least one, sampled descendant after time `t` as

`p₁₁(t) = ρ r² e^{−rt} / D(t)²`,  `1 − p₀(t) = ρ r / D(t)`,

where `D(t) = ρλ + (λ(1−ρ) − μ) e^{−rt}`, and `q(t) = ρ(1 − e^{−rt}) / D(t)`, so that
`pₙ = p₁₁ (λq)^{n−1}` is the probability of exactly `n ≥ 2` sampled descendants.

The reparametrization `λ' = ρλ`, `μ' = μ − λ(1−ρ)` has `λ' − μ' = r`, and `D(t)` is already
`λ' − μ' e^{−rt}` in these coordinates; the reconstructed-tree densities therefore depend on
`(λ, μ, ρ)` only through `(λ', μ')`.

## Main definitions

* `denom`, `p11`, `oneMinusP0`, `q`, `pn`: the quantities above.
* `lamP`, `muP`: the reparametrization.
* `redDenom`, `redP11`, `redOneMinusP0`, `redQ`: their forms in the `(λ', μ')` coordinates
  (equal to `λ` times the originals, which is the combination that reduces).
* `treeDensityStem`, `condStemDensity`: the reconstructed-tree density and its conditioning
  on at least one sampled tip.

## Main results

* `denom_eq_red`: `D(t) = λ' − μ' e^{−rt}`.
* `lam_mul_p11_eq`, `lam_mul_oneMinusP0_eq`, `lam_mul_q_eq`: `λ p₁₁`, `λ(1−p₀)` and `λq`
  depend on `(λ, μ, ρ)` only through `(λ', μ')`.

The reduction theorem and its corollaries are stated in
`WantedExt.Biology.Phylogenetics.BirthDeathTwoParameterReductionWanted`.

## References

* T. Stadler and M. Steel, "Swapping birth and death: symmetries and transformations in
  phylodynamic models", *Systematic Biology* 68(5) (2019), 852–858,
  <https://doi.org/10.1093/sysbio/syz039>, Theorem 2, Lemma 3, Theorems 4, 5, 7 and 8,
  Corollaries 9–10.
-/

open Real

@[expose] public section

namespace Domains.Biology.Phylogenetics.BirthDeathTwoParameterReduction

/-- **The denominator** `D(t) = ρλ + (λ(1−ρ) − μ) e^{−rt}` with `r = λ − μ`.

Source: T. Stadler and M. Steel, *Syst. Biol.* 68 (2019), 852–858, Theorem 2. -/
noncomputable def denom (lam mu rho t : ℝ) : ℝ :=
  rho * lam + (lam * (1 - rho) - mu) * Real.exp (-((lam - mu) * t))

/-- **The probability `p₁₁(t)`** that a lineage has exactly one sampled descendant after
time `t`.

Source: T. Stadler and M. Steel, *Syst. Biol.* 68 (2019), 852–858, Theorem 2. -/
noncomputable def p11 (lam mu rho t : ℝ) : ℝ :=
  rho * (lam - mu) ^ 2 * Real.exp (-((lam - mu) * t)) / denom lam mu rho t ^ 2

/-- **The probability `1 − p₀(t)`** that a lineage has at least one sampled descendant.

Source: T. Stadler and M. Steel, *Syst. Biol.* 68 (2019), 852–858, Theorem 2. -/
noncomputable def oneMinusP0 (lam mu rho t : ℝ) : ℝ :=
  rho * (lam - mu) / denom lam mu rho t

/-- **The quantity `q(t) = ρ(1 − e^{−rt}) / D(t)`**.

Source: T. Stadler and M. Steel, *Syst. Biol.* 68 (2019), 852–858, Theorem 2. -/
noncomputable def q (lam mu rho t : ℝ) : ℝ :=
  rho * (1 - Real.exp (-((lam - mu) * t))) / denom lam mu rho t

/-- **The probability `pₙ(t) = p₁₁ (λq)^{n−1}`** of exactly `n ≥ 1` sampled descendants.

Source: T. Stadler and M. Steel, *Syst. Biol.* 68 (2019), 852–858, Theorem 2. -/
noncomputable def pn (lam mu rho t : ℝ) (n : ℕ) : ℝ :=
  p11 lam mu rho t * (lam * q lam mu rho t) ^ (n - 1)

/-- **The reparametrized birth rate** `λ' = ρλ`.

Source: T. Stadler and M. Steel, *Syst. Biol.* 68 (2019), 852–858, the substitution before
Theorem 4. -/
def lamP (rho lam : ℝ) : ℝ := rho * lam

/-- **The reparametrized death rate** `μ' = μ − λ(1−ρ)`, possibly negative.

Source: T. Stadler and M. Steel, *Syst. Biol.* 68 (2019), 852–858, the substitution before
Theorem 4. -/
def muP (lam mu rho : ℝ) : ℝ := mu - lam * (1 - rho)

/-- **The denominator in the reparametrized coordinates** `A − B e^{−(A−B)t}`. -/
noncomputable def redDenom (A B t : ℝ) : ℝ := A - B * Real.exp (-((A - B) * t))

/-- **`λ p₁₁` in the reparametrized coordinates**: `A (A−B)² e^{−(A−B)t} / (A − B e^{−(A−B)t})²`. -/
noncomputable def redP11 (A B t : ℝ) : ℝ :=
  A * (A - B) ^ 2 * Real.exp (-((A - B) * t)) / redDenom A B t ^ 2

/-- **`λ(1−p₀)` in the reparametrized coordinates**: `A (A−B) / (A − B e^{−(A−B)t})`. -/
noncomputable def redOneMinusP0 (A B t : ℝ) : ℝ := A * (A - B) / redDenom A B t

/-- **`λq` in the reparametrized coordinates**: `A (1 − e^{−(A−B)t}) / (A − B e^{−(A−B)t})`. -/
noncomputable def redQ (A B t : ℝ) : ℝ :=
  A * (1 - Real.exp (-((A - B) * t))) / redDenom A B t

/-- **The denominator is already in the reparametrized coordinates**: `D(t) = λ' − μ' e^{−rt}`,
because `ρλ = λ'`, `λ(1−ρ) − μ = −μ'` and `r = λ − μ = λ' − μ'`. -/
theorem denom_eq_red (lam mu rho t : ℝ) :
    denom lam mu rho t = redDenom (lamP rho lam) (muP lam mu rho) t := by
  unfold denom redDenom lamP muP
  have hr : lam - mu = rho * lam - (mu - lam * (1 - rho)) := by ring
  rw [← hr]; ring

/-- **`λ p₁₁` depends only on `(λ', μ')`.** -/
theorem lam_mul_p11_eq (lam mu rho t : ℝ) :
    lam * p11 lam mu rho t = redP11 (lamP rho lam) (muP lam mu rho) t := by
  unfold p11 redP11
  rw [← denom_eq_red]
  have hr : (lamP rho lam - muP lam mu rho) = lam - mu := by unfold lamP muP; ring
  rw [hr]
  unfold lamP
  rw [mul_div_assoc']
  congr 1
  ring

/-- **`λ(1−p₀)` depends only on `(λ', μ')`.** -/
theorem lam_mul_oneMinusP0_eq (lam mu rho t : ℝ) :
    lam * oneMinusP0 lam mu rho t = redOneMinusP0 (lamP rho lam) (muP lam mu rho) t := by
  unfold oneMinusP0 redOneMinusP0
  rw [← denom_eq_red]
  have hr : (lamP rho lam - muP lam mu rho) = lam - mu := by unfold lamP muP; ring
  rw [hr]
  unfold lamP
  rw [mul_div_assoc']
  congr 1
  ring

/-- **`λq` depends only on `(λ', μ')`.** -/
theorem lam_mul_q_eq (lam mu rho t : ℝ) :
    lam * q lam mu rho t = redQ (lamP rho lam) (muP lam mu rho) t := by
  unfold q redQ
  rw [← denom_eq_red]
  have hr : (lamP rho lam - muP lam mu rho) = lam - mu := by unfold lamP muP; ring
  rw [hr]
  unfold lamP
  rw [mul_div_assoc']
  ring_nf

/-- **`λ pₙ` depends only on `(λ', μ')`**, since it is `(λ p₁₁)(λq)^{n−1}`. -/
theorem lam_mul_pn_eq (lam mu rho t : ℝ) (n : ℕ) :
    lam * pn lam mu rho t n =
      redP11 (lamP rho lam) (muP lam mu rho) t *
        (redQ (lamP rho lam) (muP lam mu rho) t) ^ (n - 1) := by
  unfold pn
  rw [← lam_mul_q_eq, ← lam_mul_p11_eq]
  ring


/-- **The unconditioned stem reconstructed-tree density** `p₁₁(t₀) ∏ᵢ λ p₁₁(tᵢ)` on the
branching times `ts`.

Source: T. Stadler and M. Steel, *Syst. Biol.* 68 (2019), 852–858, Theorem 2 (the density
`f(𝒯 ∣ L(t₀) = 1)`). -/
noncomputable def treeDensityStem (lam mu rho t0 : ℝ) (ts : List ℝ) : ℝ :=
  p11 lam mu rho t0 * (ts.map (fun ti => lam * p11 lam mu rho ti)).prod

/-- **The stem density conditioned on at least one sampled tip**, dividing by the survival
probability `1 − p₀(t₀)`.

Source: T. Stadler and M. Steel, *Syst. Biol.* 68 (2019), 852–858, Theorem 4. -/
noncomputable def condStemDensity (lam mu rho t0 : ℝ) (ts : List ℝ) : ℝ :=
  treeDensityStem lam mu rho t0 ts / oneMinusP0 lam mu rho t0

/-- **The reparametrization preserves the net rate**: `λ' − μ' = λ − μ`. -/
theorem lamP_sub_muP (lam mu rho : ℝ) : lamP rho lam - muP lam mu rho = lam - mu := by
  unfold lamP muP; ring

end Domains.Biology.Phylogenetics.BirthDeathTwoParameterReduction
