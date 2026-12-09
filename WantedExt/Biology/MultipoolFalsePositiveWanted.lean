/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.SetBernoulli
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace WantedExt.Biology.MultipoolFalsePositiveWanted

open MeasureTheory ProbabilityTheory

/-- A finite indexed family of pools satisfies (M1) pool size `n`, (M2) multiplicity `k`
for every sample, and (M3) at most one common pool for distinct samples. -/
def IsMultipool {N M : ℕ} (n k : ℕ) (pools : Fin M → Finset (Fin N)) : Prop :=
  (∀ j, (pools j).card = n) ∧
  (∀ x, (Finset.univ.filter fun j => x ∈ pools j).card = k) ∧
  (∀ x y, x ≠ y → (Finset.univ.filter fun j => x ∈ pools j ∧ y ∈ pools j).card ≤ 1)

/-- Error-free testing of every pool once, in parallel, followed by COMP decoding:
`x` is positive exactly when each pool containing it contains an infected sample. -/
def declaredPositive {N M : ℕ} (pools : Fin M → Finset (Fin N)) (x : Fin N) :
    Set (Set (Fin N)) :=
  {infected | ∀ j, x ∈ pools j → ∃ y ∈ pools j, y ∈ infected}

/-- **False-positive bound for multipool testing.** In an `(N,n,k)`-multipool with
independent infection probability `ρ`, no infected sample is missed. Given that a sample
is uninfected, COMP declares it positive with probability `q^k`, where
`q = 1 - (1 - ρ)^(n - 1)`. Given a positive result, the probability of no infection is
`(1 - ρ)*q^k / (ρ + (1 - ρ)*q^k)`. For `n ≥ 2`, `0 < ρ ≤ 1/2` and `0 < ε_fp < 1`,
the stated logarithmic lower bound on `k` makes this posterior probability at most `ε_fp`.

The infection law is Mathlib's `setBernoulli` on all `N` samples. A specified sample
`x : Fin N` ensures a nonempty population. The conditional positivity formula requires
`ρ < 1`, so the uninfected event has positive mass; the posterior formula requires a
positive-mass positive event. These are the nonzero conditioning conditions for the
source's conditional probabilities. The bound's assumptions are local to its clause.

Source: M. Täufer, "Rapid, large-scale, and effective detection of COVID-19 via non-adaptive
testing", Journal of Theoretical Biology 506 (2020), 110450, Definition 1, Eqs. (3.6)–(3.10)
and Theorem 1, https://doi.org/10.1016/j.jtbi.2020.110450. -/
theorem_wanted falsePositiveProbability_le (N n k M : ℕ)
    (pools : Fin M → Finset (Fin N)) (ρ : unitInterval) (x : Fin N)
    (hdiv : n ∣ N * k) (hmulti : IsMultipool n k pools) :
    let μ := setBernoulli (Set.univ : Set (Fin N)) ρ
    let positive := declaredPositive pools x
    let uninfected : Set (Set (Fin N)) := {s | x ∉ s}
    let q : ℝ := 1 - (1 - (ρ : ℝ)) ^ (n - 1)
    (∀ (infected : Set (Fin N)) (hx : x ∈ infected), infected ∈ positive) ∧
    (∀ (hρ1 : (ρ : ℝ) < 1), (cond μ uninfected).real positive = q ^ k) ∧
    (∀ (hcpositive : μ positive ≠ 0),
      (cond μ positive).real uninfected =
        (1 - (ρ : ℝ)) * q ^ k / ((ρ : ℝ) + (1 - (ρ : ℝ)) * q ^ k)) ∧
    (∀ (ε_fp : ℝ) (hn : 2 ≤ n) (hρ : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2)
      (hε0 : 0 < ε_fp) (hε1 : ε_fp < 1)
      (hk : (Real.log (ε_fp / (1 - ε_fp)) + Real.log ((ρ : ℝ) / (1 - (ρ : ℝ)))) /
        Real.log q ≤ (k : ℝ)),
      (cond μ positive).real uninfected ≤ ε_fp)

end WantedExt.Biology.MultipoolFalsePositiveWanted
