/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.AverageCausalEffectsWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace WantedExt.Biology.HorvitzThompsonWanted

open scoped BigOperators
open WantedExt.Biology.AverageCausalEffectsWanted

/-- Horvitz–Thompson estimator of the average direct effect at assignment `w`:
`(1/n) ∑ i, (W i * Y i w / π i - (1 - W i) * Y i w / (1 - π i))`, where `W i` is one
if `w i` is true and zero otherwise. The observed outcome is `Y i w`. -/
noncomputable def horvitzThompsonADE {n : ℕ} (Y : Fin n → (Fin n → Bool) → ℝ)
    (π : Fin n → ℝ) (w : Fin n → Bool) : ℝ :=
  (∑ i, ((if w i then Y i w / π i else 0) - (if w i then 0 else Y i w / (1 - π i)))) / (n : ℝ)

/-- Horvitz–Thompson estimator of the average indirect effect at assignment `w`:
`(1/n) ∑ i, ∑ j ≠ i with E i j, (W i * Y j w / π i - (1 - W i) * Y j w / (1 - π i))`,
where `W i` is one if `w i` is true and zero otherwise. Units `j` with `E i j = false`
contribute zero; the sum over `j` is divided by `n`, not by `n(n - 1)`. The observed
outcome is `Y j w`. -/
noncomputable def horvitzThompsonAIE {n : ℕ} (Y : Fin n → (Fin n → Bool) → ℝ)
    (π : Fin n → ℝ) (E : Fin n → Fin n → Bool) (w : Fin n → Bool) : ℝ :=
  (∑ i, ∑ j ∈ Finset.univ.erase i,
    (if E i j
      then ((if w i then Y j w / π i else 0) - (if w i then 0 else Y j w / (1 - π i)))
      else 0)) / (n : ℝ)

/-- For a finite nonempty population and independent Bernoulli treatments with deterministic
probabilities strictly between zero and one, the Horvitz–Thompson estimators of the average
direct and indirect effects are unbiased: their expectations under the Bernoulli design
(`designExpectation` under `bernoulliWeight π`) equal `averageDirectEffect` and
`averageIndirectEffect`. The interference graph `E` is known in the sense that `E i j = false`
implies unit `j`'s outcome does not depend on unit `i`'s treatment; this is vacuous if all
`E i j` are true. Quantifying over an arbitrary fixed potential-outcome table `Y` expresses the
identity conditional on any realization of the potential outcomes, allowing interference. `hn`
states the source's nonempty finite-population convention.

Source: Y. Hu, S. Li and S. Wager, "Average direct and indirect causal effects under
interference", Biometrika (2022), Appendix A, Equations (A1)–(A3) and Theorem 2 with its proof,
https://doi.org/10.1093/biomet/asac008. -/
public theorem_wanted horvitzThompsonADE_AIE_unbiased
    (n : ℕ) (hn : 0 < n)
    (Y : Fin n → (Fin n → Bool) → ℝ)
    (π : Fin n → ℝ) (hπ : ∀ i, 0 < π i ∧ π i < 1)
    (E : Fin n → Fin n → Bool)
    (hE : ∀ (i j : Fin n) (w : Fin n → Bool), E i j = false →
      Y j (Function.update w i true) = Y j (Function.update w i false)) :
    designExpectation (bernoulliWeight π) (horvitzThompsonADE Y π) =
      averageDirectEffect Y (bernoulliWeight π) ∧
    designExpectation (bernoulliWeight π) (horvitzThompsonAIE Y π E) =
      averageIndirectEffect Y (bernoulliWeight π)

end WantedExt.Biology.HorvitzThompsonWanted
