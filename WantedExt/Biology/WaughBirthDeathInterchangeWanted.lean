/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace WantedExt.Biology.WaughBirthDeathInterchangeWanted

open scoped BigOperators

/-- Kendall's extinction parameter `α(t)` for a linear birth–death process with
per-capita birth rate `lam` and death rate `mu`: for `lam ≠ mu`,
`mu * (exp ((lam - mu) * t) - 1) / (lam * exp ((lam - mu) * t) - mu)`, and
`lam * t / (1 + lam * t)` when `lam = mu`. For `lam, mu ≥ 0` and `t ≥ 0`,
starting from one individual, this is the probability of extinction by time `t`.
The formula is totalized to all real inputs: division by zero is zero, and the
`lam = mu` branch is the continuous limit of the general branch. -/
noncomputable def birthDeathAlpha (lam mu t : ℝ) : ℝ :=
  if lam = mu then lam * t / (1 + lam * t)
  else mu * (Real.exp ((lam - mu) * t) - 1) / (lam * Real.exp ((lam - mu) * t) - mu)

/-- Kendall's offspring parameter `β(t)` for a linear birth–death process with
per-capita birth rate `lam` and death rate `mu`: for `lam ≠ mu`,
`lam * (exp ((lam - mu) * t) - 1) / (lam * exp ((lam - mu) * t) - mu)`, and
`lam * t / (1 + lam * t)` when `lam = mu`. For `lam, mu ≥ 0` and `t ≥ 0`,
starting from one individual, conditional on non-extinction the population at
time `t` is shifted-geometric with success probability `1 - β(t)`. Totalized as
in `birthDeathAlpha`. -/
noncomputable def birthDeathBeta (lam mu t : ℝ) : ℝ :=
  if lam = mu then lam * t / (1 + lam * t)
  else lam * (Real.exp ((lam - mu) * t) - 1) / (lam * Real.exp ((lam - mu) * t) - mu)

/-- The `j`-th summand of Kendall's closed form for `birthDeathTransProb`: with
extinction parameter `α` and offspring parameter `β`, the term for exactly `j`
of the `n` founders surviving. The `j = 0` term is the all-extinct mass, present
only when `m = 0`; for `1 ≤ j ≤ m` the survivors' total offspring follows the
negative-binomial law with `j` successes. Terms with `j > m` vanish. -/
noncomputable def birthDeathSummand (α β : ℝ) (n m j : ℕ) : ℝ :=
  (n.choose j : ℝ) * α ^ (n - j) * (1 - α) ^ j *
    (if j = 0 then (if m = 0 then 1 else 0)
      else if j ≤ m then
        ((m - 1).choose (j - 1) : ℝ) * (1 - β) ^ j * β ^ (m - j)
      else 0)

/-- Transition probability `p_{n,m}(t ∣ lam, mu)` of a linear birth–death process
with per-capita birth rate `lam` and death rate `mu`: the probability that the
process started from `n` individuals has `m` individuals after time `t`. This is
Kendall's closed form, summing `birthDeathSummand` over the number of surviving
founders with parameters `birthDeathAlpha` and `birthDeathBeta`. For
`lam, mu ≥ 0` and `t ≥ 0` this is the process transition probability; the
definition is totalized to all real rates and times. -/
noncomputable def birthDeathTransProb (lam mu t : ℝ) (n m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1),
    birthDeathSummand (birthDeathAlpha lam mu t) (birthDeathBeta lam mu t) n m j

/-- The rate-tilted transition weight
`lam ^ n * mu ^ m * p_{n,m}(t ∣ lam, mu)`, where `p` is `birthDeathTransProb`.
For `lam, mu ≥ 0` and `t ≥ 0` this is the source's `λⁿμᵐ p_{n,m}(t ∣ λ, μ)`. -/
noncomputable def birthDeathTilted (lam mu t : ℝ) (n m : ℕ) : ℝ :=
  lam ^ n * mu ^ m * birthDeathTransProb lam mu t n m

/-- **Waugh's birth–death interchange symmetry (Waugh 1958; Stadler–Steel
Theorem 1).** For a linear birth–death process with per-capita birth rate
`lam ≥ 0` and death rate `mu ≥ 0`, the diagonal transition probabilities are
unchanged when the two rates are swapped: `p_{n,n}(t ∣ lam, mu)` equals
`p_{n,n}(t ∣ mu, lam)` for every `n ≥ 1` and `t ≥ 0`. More generally, the
rate-tilted weights `lam ^ n * mu ^ m * p_{n,m}(t ∣ lam, mu)` are unchanged by
the swap for every `m` and `n ≥ 1`. In particular, the `n = 1` diagonal case
says one individual's chance of having exactly one descendant after time `t` is
the same under `(lam, mu)` as under `(mu, lam)`. The birth rate is written
`lam` since `λ` is reserved in Lean; `t ≥ 0` is the source's time domain.

Source: T. Stadler and M. Steel, "Swapping birth and death: symmetries and
transformations in phylodynamic models", Systematic Biology 68(5) (2019)
852–858, https://doi.org/10.1093/sysbio/syz039, PMCID PMC6701459, Theorem 1. -/
public theorem_wanted waugh_birth_death_interchange (lam mu t : ℝ) (n m : ℕ)
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (ht : 0 ≤ t) (hn : 1 ≤ n) :
    birthDeathTransProb lam mu t n n = birthDeathTransProb mu lam t n n ∧
    birthDeathTilted lam mu t n m = birthDeathTilted mu lam t n m

end WantedExt.Biology.WaughBirthDeathInterchangeWanted
