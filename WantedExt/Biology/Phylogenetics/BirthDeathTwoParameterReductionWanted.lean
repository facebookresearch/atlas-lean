/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.BirthDeathTwoParameterReduction

/-!
# The two-parameter reduction theorem

The page's theorem for the sampled birth–death quantities of
`Domains.Biology.Phylogenetics.BirthDeathTwoParameterReduction`: the conditioned
reconstructed-tree densities depend on `(λ, μ, ρ)` only through `(λ', μ')`; the Waugh
interchange symmetries hold in these coordinates; two triples with the same `(λ', μ')` give
the same conditioned densities; and a sampled model has an equivalent complete-sampling model
exactly when `μ/λ ≥ 1 − ρ`.

## References

* T. Stadler and M. Steel, "Swapping birth and death: symmetries and transformations in
  phylodynamic models", *Systematic Biology* 68(5) (2019), 852–858,
  <https://doi.org/10.1093/sysbio/syz039>, Theorem 2, Lemma 3, Theorems 4, 5, 7 and 8,
  Corollaries 9–10.
-/

open Domains.Biology.Phylogenetics.BirthDeathTwoParameterReduction

@[expose] public section

namespace WantedExt.Biology.Phylogenetics.BirthDeathTwoParameterReductionWanted

/-- **The conditioned stem density depends only on `(λ', μ')`** (Theorem 4). Two parameter
triples with the same reparametrized pair give the same stem density conditioned on at least
one sampled tip, at every stem age and branching times.

Source: T. Stadler and M. Steel, "Swapping birth and death: symmetries and transformations in
phylodynamic models", *Systematic Biology* 68(5) (2019), 852–858,
https://doi.org/10.1093/sysbio/syz039, Theorem 2 and Theorem 4. -/
theorem_wanted condStemDensity_eq_of_reparam
    {lam₁ mu₁ rho₁ lam₂ mu₂ rho₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hmu₁ : 0 ≤ mu₁) (hrho₁ : rho₁ ∈ Set.Ioc (0 : ℝ) 1)
    (hlam₂ : 0 < lam₂) (hmu₂ : 0 ≤ mu₂) (hrho₂ : rho₂ ∈ Set.Ioc (0 : ℝ) 1)
    (hlamEq : lamP rho₁ lam₁ = lamP rho₂ lam₂)
    (hmuEq : muP lam₁ mu₁ rho₁ = muP lam₂ mu₂ rho₂)
    (t0 : ℝ) (ts : List ℝ) :
    condStemDensity lam₁ mu₁ rho₁ t0 ts = condStemDensity lam₂ mu₂ rho₂ t0 ts

/-- **Waugh's interchange symmetries in the reparametrized coordinates** (Theorem 5). With
`p̃₀ = (1 − p₀)/ρ` and `q̃ = q/ρ` (functions of `(λ', μ')` by the reduction), swapping `λ'`
and `μ'` acts on them as the source's birth–death interchange.

Source: T. Stadler and M. Steel, "Swapping birth and death: symmetries and transformations in
phylodynamic models", *Systematic Biology* 68(5) (2019), 852–858,
https://doi.org/10.1093/sysbio/syz039, Lemma 3 and Theorem 5. -/
theorem_wanted waugh_symmetry {A B t : ℝ} (hAB : A - B ≠ 0) (hA : 0 < A) :
    A * redOneMinusP0 A B t / A = B * redOneMinusP0 B A t / B *
        (A / B) ∧
      redQ A B t = redQ B A t

/-- **Equivalent triples** (Theorems 7–8). Two parameter triples with `λρ = λ̂ρ̂` and
`μ − λ(1−ρ) = μ̂ − λ̂(1−ρ̂)` — that is, the same `(λ', μ')` — give the same conditioned
densities, so the sampling fraction is not identifiable from a reconstructed tree; and for
every target sampling fraction a matching triple with a nonnegative death rate exists under
the stated bound.

Source: T. Stadler and M. Steel, "Swapping birth and death: symmetries and transformations in
phylodynamic models", *Systematic Biology* 68(5) (2019), 852–858,
https://doi.org/10.1093/sysbio/syz039, Theorems 7 and 8. -/
theorem_wanted exists_equivalent_triple {lam mu rho : ℝ}
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (hrho : rho ∈ Set.Ioc (0 : ℝ) 1)
    {rhat : ℝ} (hrhat : rhat ∈ Set.Ioc (0 : ℝ) 1)
    (hbound : mu / lam < 1 → rhat ≤ rho / (1 - mu / lam)) :
    ∃ lhat mhat : ℝ, 0 < lhat ∧ 0 ≤ mhat ∧
      lamP rhat lhat = lamP rho lam ∧ muP lhat mhat rhat = muP lam mu rho

/-- **The complete-sampling criterion** (Corollaries 9–10). With `μ/λ < 1`, a sampled
birth–death model has an equivalent complete-sampling model (`ρ̂ = 1`) if and only if
`μ/λ ≥ 1 − ρ`.

Source: T. Stadler and M. Steel, "Swapping birth and death: symmetries and transformations in
phylodynamic models", *Systematic Biology* 68(5) (2019), 852–858,
https://doi.org/10.1093/sysbio/syz039, Corollaries 9 and 10. -/
theorem_wanted exists_completeSampling_iff {lam mu rho : ℝ}
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (hrho : rho ∈ Set.Ioc (0 : ℝ) 1)
    (hsub : mu / lam < 1) :
    (∃ lhat mhat : ℝ, 0 < lhat ∧ 0 ≤ mhat ∧
        lamP 1 lhat = lamP rho lam ∧ muP lhat mhat 1 = muP lam mu rho) ↔
      1 - rho ≤ mu / lam

end WantedExt.Biology.Phylogenetics.BirthDeathTwoParameterReductionWanted
