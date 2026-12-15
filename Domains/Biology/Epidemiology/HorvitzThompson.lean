/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.AverageCausalEffects
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring


/-!
# Horvitz–Thompson estimators under interference

`WantedExt.Biology.HorvitzThompsonWanted.horvitzThompsonADE` and
`WantedExt.Biology.HorvitzThompsonWanted.horvitzThompsonAIE` define the observed estimators.

## Main results

`WantedExt.Biology.HorvitzThompsonWanted.horvitzThompsonADE_AIE_unbiased` proves both
estimators unbiased for a nonempty finite population, independent Bernoulli treatments
with probabilities strictly between zero and one, arbitrary potential outcomes, and a known
interference graph whose absent edges imply invariance under treatment updates. The proof
uses `WantedExt.Biology.HorvitzThompsonWanted.coordinate_unbiased` to split assignments at
one coordinate, then exchanges finite sums and removes zero contrasts.

Source: Y. Hu, S. Li and S. Wager, "Average direct and indirect causal effects under
interference", Biometrika (2022), Appendix A, Equations (A1)–(A3) and Theorem 2 with its proof,
https://doi.org/10.1093/biomet/asac008.
-/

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

private theorem coordinate_unbiased {n : ℕ} (f : (Fin n → Bool) → ℝ)
    (π : Fin n → ℝ) (i : Fin n) (hπ : 0 < π i ∧ π i < 1) :
    designExpectation (bernoulliWeight π)
      (fun w => (if w i then f w / π i else 0) -
        (if w i then 0 else f w / (1 - π i))) =
    designExpectation (bernoulliWeight π)
      (fun w => f (Function.update w i true) - f (Function.update w i false)) := by
  classical
  let e := Equiv.funSplitAt i Bool
  unfold designExpectation
  rw [← e.symm.sum_comp, ← e.symm.sum_comp]
  simp only [Fintype.sum_prod_type_right, Fintype.sum_bool]
  apply Finset.sum_congr rfl
  intro v _
  have hup (b b' : Bool) : Function.update (e.symm (b, v)) i b' = e.symm (b', v) := by
    apply e.injective
    ext j
    · simp [e]
    · simp [e, j.property]
  let q : ℝ := ∏ j ∈ Finset.univ.erase i,
    if e.symm (false, v) j then π j else 1 - π j
  have hm (b : Bool) : bernoulliWeight π (e.symm (b, v)) =
      (if b then π i else 1 - π i) * q := by
    unfold bernoulliWeight
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [e, Equiv.funSplitAt_symm_apply, ↓reduceDIte]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    simp [e, hji]
  rw [hup false true, hup true false, hup false false, hup true true, hm false, hm true]
  simp [e]
  field_simp [ne_of_gt hπ.1, ne_of_gt (sub_pos.mpr hπ.2)]
  ring

/-- Expectation commutes with a population average: if the design expectation of each `g i`
is `c i`, then the design expectation of `(∑ i, g i w) / n` is `(∑ i, c i) / n`. -/
private theorem designExpectation_sum_div {n : ℕ} {mass : (Fin n → Bool) → ℝ}
    {g : Fin n → (Fin n → Bool) → ℝ} {c : Fin n → ℝ}
    (h : ∀ i, designExpectation mass (g i) = c i) :
    designExpectation mass (fun w => (∑ i, g i w) / (n : ℝ)) = (∑ i, c i) / (n : ℝ) := by
  unfold designExpectation at h ⊢
  simp_rw [← mul_div_assoc, Finset.mul_sum, ← h]
  rw [← Finset.sum_div, Finset.sum_comm]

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
public theorem horvitzThompsonADE_AIE_unbiased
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
    := by
  classical
  have _ := hn
  constructor
  · unfold horvitzThompsonADE averageDirectEffect
    exact designExpectation_sum_div fun i => coordinate_unbiased (Y i) π i (hπ i)
  · unfold horvitzThompsonAIE averageIndirectEffect
    refine designExpectation_sum_div fun i => ?_
    simp only [designExpectation, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    cases he : E i j with
    | true =>
      simp only [↓reduceIte]
      exact coordinate_unbiased (Y j) π i (hπ i)
    | false =>
      simp [he, hE i j]

end WantedExt.Biology.HorvitzThompsonWanted
