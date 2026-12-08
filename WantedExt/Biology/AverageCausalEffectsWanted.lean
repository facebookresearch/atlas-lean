/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace WantedExt.Biology.AverageCausalEffectsWanted

open scoped BigOperators

/-- Joint assignment mass for independent Bernoulli coordinates when `0 ≤ π i ≤ 1`.
The same product on all real parameter vectors supplies the polynomial extension used below. -/
noncomputable def bernoulliWeight {n : ℕ} (π : Fin n → ℝ) (w : Fin n → Bool) : ℝ :=
  ∏ i, if w i then π i else 1 - π i

/-- Expectation under an assignment law with nonnegative masses summing to one. -/
noncomputable def designExpectation {n : ℕ} (mass : (Fin n → Bool) → ℝ)
    (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ w, mass w * f w

/-- Average direct effect `(1/n) ∑ i, E[Y i (w with w i := true) - Y i (w with w i := false)]`:
for each unit `i`, the expectation under the assignment masses `mass` (`designExpectation`) of
the change in unit `i`'s outcome when its own treatment is set to treated rather than untreated
while the other units keep the assignment `w`; the sum over units is divided by `n`. -/
noncomputable def averageDirectEffect {n : ℕ} (Y : Fin n → (Fin n → Bool) → ℝ)
    (mass : (Fin n → Bool) → ℝ) : ℝ :=
  (∑ i, designExpectation mass
    (fun w => Y i (Function.update w i true) - Y i (Function.update w i false))) / (n : ℝ)

/-- Average indirect effect
`(1/n) ∑ i, ∑ j ≠ i, E[Y j (w with w i := true) - Y j (w with w i := false)]`: for each unit `i`,
the expectation under the assignment masses `mass` (`designExpectation`) of the change in each
other unit `j`'s outcome when unit `i`'s treatment is set to treated rather than untreated while
the others keep `w`, summed over `j ≠ i`; the sum over `i` is divided by `n`, not by
`n(n - 1)`. -/
noncomputable def averageIndirectEffect {n : ℕ} (Y : Fin n → (Fin n → Bool) → ℝ)
    (mass : (Fin n → Bool) → ℝ) : ℝ :=
  (∑ i, ∑ j ∈ Finset.univ.erase i, designExpectation mass
    (fun w => Y j (Function.update w i true) - Y j (Function.update w i false))) / (n : ℝ)

/-- Average overall effect, the sum of the average direct and indirect effects. -/
noncomputable def averageOverallEffect {n : ℕ} (Y : Fin n → (Fin n → Bool) → ℝ)
    (mass : (Fin n → Bool) → ℝ) : ℝ :=
  averageDirectEffect Y mass + averageIndirectEffect Y mass

/-- Expected observed population mean under the Bernoulli design, extended polynomially
to all real parameter vectors. The observed outcome at assignment `w` is `Y i w`. -/
noncomputable def policyMean {n : ℕ} (Y : Fin n → (Fin n → Bool) → ℝ)
    (π : Fin n → ℝ) : ℝ :=
  designExpectation (bernoulliWeight π) (fun w => (∑ i, Y i w) / (n : ℝ))

/-- Infinitesimal policy effect: sum of the partial derivatives of the policy mean. -/
noncomputable def infinitesimalPolicyEffect {n : ℕ} (Y : Fin n → (Fin n → Bool) → ℝ)
    (π : Fin n → ℝ) : ℝ :=
  ∑ k, deriv (fun p => policyMean Y (Function.update π k p)) (π k)

/-- For a finite nonempty population and independent Bernoulli treatments with deterministic
probabilities strictly between zero and one, the average overall effect equals the infinitesimal
policy effect. Quantifying over an arbitrary fixed potential-outcome table `Y` expresses the
identity conditional on any realization of the potential outcomes, allowing interference.

Without interference (equal own-treatment coordinates give equal outcomes), under any assignment
law the average indirect effect is zero and the average direct effect is the usual average
treatment effect. The all-treated and all-untreated vectors specify its two own-treatment
outcomes under this condition. `hn` states the source's nonempty finite-population convention;
nonnegative normalized masses express an arbitrary assignment law. No regularity assumptions
on `Y` are needed on the finite assignment space.

Source: Y. Hu, S. Li and S. Wager, "Average direct and indirect causal effects under
interference", Biometrika (2022), Assumption 1, Definitions 1–4, Theorem 1 and its appendix proof,
https://doi.org/10.1093/biomet/asac008. -/
public theorem_wanted averageOverallEffect_eq_infinitesimalPolicyEffect
    (n : ℕ) (hn : 0 < n) (Y : Fin n → (Fin n → Bool) → ℝ) :
    (∀ (π : Fin n → ℝ), (∀ i, 0 < π i ∧ π i < 1) →
      averageOverallEffect Y (bernoulliWeight π) = infinitesimalPolicyEffect Y π) ∧
    ((∀ (i : Fin n) (w w' : Fin n → Bool), w i = w' i → Y i w = Y i w') →
      ∀ (mass : (Fin n → Bool) → ℝ), (∀ w, 0 ≤ mass w) → (∑ w, mass w) = 1 →
        averageIndirectEffect Y mass = 0 ∧
        averageDirectEffect Y mass =
          (∑ i, (Y i (fun _ => true) - Y i (fun _ => false))) / (n : ℝ))

end WantedExt.Biology.AverageCausalEffectsWanted
