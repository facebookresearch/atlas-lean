/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Function.Basic

/-!
# Average direct, indirect and overall effects under interference

Joint Bernoulli assignment masses (`bernoulliWeight`) and expectations under assignment
laws (`designExpectation`); the average direct, indirect and overall effects
(`averageDirectEffect`, `averageIndirectEffect`, `averageOverallEffect`); the expected
observed population mean (`policyMean`) and the infinitesimal policy effect
(`infinitesimalPolicyEffect`, the sum of its partial derivatives). The main theorem states
that for a nonempty finite population and independent Bernoulli treatments with
probabilities strictly between zero and one, the average overall effect equals the
infinitesimal policy effect; without interference, under any assignment law given by
nonnegative masses summing to one, the average indirect effect is zero and the average
direct effect is the usual average treatment effect.

Source: Y. Hu, S. Li and S. Wager, "Average direct and indirect causal effects under
interference", Biometrika (2022), Assumption 1, Definitions 1–4, Theorem 1 and its appendix proof,
https://doi.org/10.1093/biomet/asac008.
-/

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

/-- Product of the Bernoulli coordinate masses away from `k`;
the cofactor of the `k`th coordinate. -/
private noncomputable def restWeight {n : ℕ} (π : Fin n → ℝ) (w : Fin n → Bool) (k : Fin n) : ℝ :=
  ∏ i ∈ Finset.univ.erase k, if w i then π i else 1 - π i

/-- The joint mass factors as the `k`th coordinate mass times `restWeight`. -/
private theorem bernoulliWeight_eq {n : ℕ} (π : Fin n → ℝ) (w : Fin n → Bool) (k : Fin n) :
    bernoulliWeight π w = (if w k then π k else 1 - π k) * restWeight π w k := by
  unfold bernoulliWeight restWeight
  have h := Finset.mul_prod_erase Finset.univ (fun i => if w i then π i else 1 - π i)
    (Finset.mem_univ k)
  rw [← h]

/-- `restWeight` at `k` ignores the `k`th coordinate of the assignment. -/
private theorem restWeight_update {n : ℕ} (π : Fin n → ℝ) (w : Fin n → Bool) (k : Fin n)
    (b : Bool) :
    restWeight π (Function.update w k b) k = restWeight π w k := by
  unfold restWeight
  apply Finset.prod_congr rfl
  intro i hi
  have hik : i ≠ k := by
    simpa [Finset.mem_erase] using hi
  rw [Function.update_of_ne hik b w]

/-- `restWeight` at `k` ignores the `k`th coordinate of the parameter vector. -/
private theorem restWeight_update_pi {n : ℕ} (π : Fin n → ℝ) (w : Fin n → Bool)
    (k : Fin n) (p : ℝ) :
    restWeight (Function.update π k p) w k = restWeight π w k := by
  unfold restWeight
  apply Finset.prod_congr rfl
  intro i hi
  have hik : i ≠ k := by
    simpa [Finset.mem_erase] using hi
  rw [Function.update_of_ne hik p π]

/-- For `u k = true`, the two fiber masses above `u` sum to `restWeight`. -/
private theorem fiber_mass_sum {n : ℕ} (π : Fin n → ℝ) (k : Fin n) (u : Fin n → Bool)
    (hu : u k = true) :
    bernoulliWeight π u + bernoulliWeight π (Function.update u k false)
      = restWeight π u k := by
  rw [bernoulliWeight_eq π u k, bernoulliWeight_eq π (Function.update u k false) k]
  simp only [hu, ↓reduceIte, Function.update_self, Bool.false_eq_true]
  rw [restWeight_update π u k false]
  ring

/-- Flipping coordinate `k` exchanges the `false`-fiber with the `true`-fiber. -/
private def fiberEquiv {n : ℕ} (k : Fin n) :
    { w : Fin n → Bool // w k = false } ≃ { u : Fin n → Bool // u k = true } where
  toFun w := ⟨Function.update w.val k true, Function.update_self k true w.val⟩
  invFun u := ⟨Function.update u.val k false, Function.update_self k false u.val⟩
  left_inv w := by
    simp only
    have h1 : Function.update (Function.update w.val k true) k false
        = Function.update w.val k false :=
      Function.update_idem true false w.val
    have h2 : Function.update w.val k false = w.val := by
      rw [Function.update_eq_self_iff]
      exact w.property.symm
    simp [h1, h2]
  right_inv u := by
    simp only
    have h1 : Function.update (Function.update u.val k false) k true
        = Function.update u.val k true :=
      Function.update_idem false true u.val
    have h2 : Function.update u.val k true = u.val := by
      rw [Function.update_eq_self_iff]
      exact u.property.symm
    simp [h1, h2]

/-- Reindex a sum over the `false`-fiber as a sum over the `true`-fiber. -/
private theorem sum_false_eq_sum_true_update {n : ℕ} (k : Fin n) (f : (Fin n → Bool) → ℝ) :
    (∑ w ∈ Finset.univ.filter (fun w => w k = false), f w)
      = ∑ u ∈ Finset.univ.filter (fun u => u k = true), f (Function.update u k false) := by
  have hleft : (∑ w ∈ Finset.univ.filter (fun w => w k = false), f w)
      = ∑ w : { w : Fin n → Bool // w k = false }, f w.val := by
    rw [Finset.sum_subtype]
    intro x
    simp
  have hright : (∑ u ∈ Finset.univ.filter (fun u => u k = true), f (Function.update u k false))
      = ∑ u : { u : Fin n → Bool // u k = true }, f (Function.update u.val k false) := by
    rw [Finset.sum_subtype]
    intro x
    simp
  rw [hleft, hright]
  have hcomp := Equiv.sum_comp (fiberEquiv k)
    (fun u : { u : Fin n → Bool // u k = true } => f (Function.update u.val k false))
  have hcongr : ∀ w : { w : Fin n → Bool // w k = false },
      (fun u : { u : Fin n → Bool // u k = true } => f (Function.update u.val k false))
        (fiberEquiv k w) = f w.val := by
    intro w
    change f (Function.update (Function.update w.val k true) k false) = f w.val
    have h1 : Function.update (Function.update w.val k true) k false
        = Function.update w.val k false :=
      Function.update_idem true false w.val
    have h2 : Function.update w.val k false = w.val := by
      rw [Function.update_eq_self_iff]
      exact w.property.symm
    rw [h1, h2]
  simp_rw [hcongr] at hcomp
  exact hcomp

/-- A sum over all assignments is the sum over the `true`-fiber of both fiber values. -/
private theorem sum_univ_eq_sum_true_add {n : ℕ} (k : Fin n) (f : (Fin n → Bool) → ℝ) :
    (∑ w, f w) = ∑ u ∈ Finset.univ.filter (fun u => u k = true),
      (f u + f (Function.update u k false)) := by
  have hsplit :=
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun w : Fin n → Bool => w k = true) f
  have hnot : Finset.univ.filter (fun w : Fin n → Bool => ¬w k = true)
      = Finset.univ.filter (fun w => w k = false) := by
    ext w
    simp [Bool.not_eq_true]
  rw [hnot] at hsplit
  have hreindex := sum_false_eq_sum_true_update k f
  rw [hreindex] at hsplit
  rw [← Finset.sum_add_distrib] at hsplit
  exact hsplit.symm

/-- The expected total contrast at `k` equals the `restWeight`-weighted fiber sum. -/
private theorem expect_total_eq_fiber {n : ℕ} (Y : Fin n → (Fin n → Bool) → ℝ)
    (π : Fin n → ℝ) (k : Fin n) :
    designExpectation (bernoulliWeight π) (fun w =>
      (∑ j, Y j (Function.update w k true)) - (∑ j, Y j (Function.update w k false)))
    = ∑ u ∈ Finset.univ.filter (fun u => u k = true),
      restWeight π u k * ((∑ j, Y j u) - (∑ j, Y j (Function.update u k false))) := by
  unfold designExpectation
  rw [sum_univ_eq_sum_true_add k]
  apply Finset.sum_congr rfl
  intro u hu
  dsimp only
  have huk : u k = true := by simpa using hu
  have e1 : Function.update u k true = u :=
    Function.update_eq_self_iff.mpr huk.symm
  have e2 : Function.update (Function.update u k false) k true = u :=
    (Function.update_idem false true u).trans e1
  have e3 : Function.update (Function.update u k false) k false
      = Function.update u k false :=
    Function.update_idem false false u
  have g1 : (∑ j, Y j (Function.update u k true)) = ∑ j, Y j u := by rw [e1]
  have g2 : (∑ j, Y j (Function.update (Function.update u k false) k true))
      = ∑ j, Y j u := by rw [e2]
  have g3 : (∑ j, Y j (Function.update (Function.update u k false) k false))
      = ∑ j, Y j (Function.update u k false) := by rw [e3]
  rw [g1, g2, g3, ← add_mul, fiber_mass_sum π k u huk]

/-- The policy mean in `p` is differentiable with the coordinatewise derivative. -/
private theorem deriv_policyMean_update {n : ℕ} (Y : Fin n → (Fin n → Bool) → ℝ)
    (π : Fin n → ℝ) (k : Fin n) (x : ℝ) :
    HasDerivAt (fun p => policyMean Y (Function.update π k p))
      (∑ w, ((if w k then (1 : ℝ) else -1) * restWeight π w k * ((∑ i, Y i w) / (n : ℝ)))) x := by
  unfold policyMean designExpectation
  have hterm : ∀ w : Fin n → Bool, HasDerivAt
      (fun p => bernoulliWeight (Function.update π k p) w * ((∑ i, Y i w) / (n : ℝ)))
      ((if w k then (1 : ℝ) else -1) * restWeight π w k * ((∑ i, Y i w) / (n : ℝ))) x := by
    intro w
    have hbw : ∀ p : ℝ, bernoulliWeight (Function.update π k p) w
        = (if w k then p else 1 - p) * restWeight π w k := by
      intro p
      have h := bernoulliWeight_eq (Function.update π k p) w k
      simpa [Function.update_self, restWeight_update_pi π w k p] using h
    by_cases hw : w k = true
    · have hfun : (fun p => bernoulliWeight (Function.update π k p) w * ((∑ i, Y i w) / (n : ℝ)))
          = (fun p => p * (restWeight π w k * ((∑ i, Y i w) / (n : ℝ)))) := by
        funext p
        rw [hbw p]
        simp [hw]
        ring
      have hderiv : HasDerivAt (fun p : ℝ => p * (restWeight π w k * ((∑ i, Y i w) / (n : ℝ))))
          (1 * (restWeight π w k * ((∑ i, Y i w) / (n : ℝ)))) x := by
        have hid := hasDerivAt_id x
        have h2 := hid.mul_const (restWeight π w k * ((∑ i, Y i w) / (n : ℝ)))
        simpa [id] using h2
      rw [hfun]
      simpa [hw] using hderiv
    · have hfun : (fun p => bernoulliWeight (Function.update π k p) w * ((∑ i, Y i w) / (n : ℝ)))
          = (fun p => (1 - p) * (restWeight π w k * ((∑ i, Y i w) / (n : ℝ)))) := by
        funext p
        rw [hbw p]
        simp [hw]
        ring
      have hderiv : HasDerivAt
          (fun p : ℝ => (1 - p) * (restWeight π w k * ((∑ i, Y i w) / (n : ℝ))))
          ((-1) * (restWeight π w k * ((∑ i, Y i w) / (n : ℝ)))) x := by
        have hid := hasDerivAt_id x
        have hsub : HasDerivAt (fun p : ℝ => 1 - id p) (-1) x := hid.const_sub 1
        have h2 := hsub.mul_const (restWeight π w k * ((∑ i, Y i w) / (n : ℝ)))
        simpa [id] using h2
      rw [hfun]
      simpa [hw] using hderiv
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    (fun w _ => hterm w)
  simpa using hsum

/-- The `k`th partial derivative of the policy mean is the fiber sum divided by `n`. -/
private theorem deriv_eq_fiber_div {n : ℕ} (Y : Fin n → (Fin n → Bool) → ℝ)
    (π : Fin n → ℝ) (k : Fin n) :
    deriv (fun p => policyMean Y (Function.update π k p)) (π k)
    = (∑ u ∈ Finset.univ.filter (fun u => u k = true),
        restWeight π u k * ((∑ j, Y j u) - (∑ j, Y j (Function.update u k false)))) / (n : ℝ) := by
  have hderiv := (deriv_policyMean_update Y π k (π k)).deriv
  rw [hderiv]
  have hterm : ∀ w : Fin n → Bool,
      (if w k then (1 : ℝ) else -1) * restWeight π w k * ((∑ i, Y i w) / (n : ℝ))
      = ((if w k then (1 : ℝ) else -1) * restWeight π w k * (∑ i, Y i w)) / (n : ℝ) := by
    intro w
    ring
  simp_rw [hterm, div_eq_mul_inv]
  rw [← Finset.sum_mul]
  congr 1
  have hpair := sum_univ_eq_sum_true_add k
    (fun w => (if w k then (1 : ℝ) else -1) * restWeight π w k * (∑ i, Y i w))
  rw [hpair]
  apply Finset.sum_congr rfl
  intro u hu
  have huk : u k = true := by simpa using hu
  simp [huk, restWeight_update π u k false]
  ring

/-- Summing unit contrasts over `j` is the expectation of the total contrast. -/
private theorem sum_expect_eq_expect_sum {n : ℕ} (Y : Fin n → (Fin n → Bool) → ℝ)
    (mass : (Fin n → Bool) → ℝ) (k : Fin n) :
    (∑ j, designExpectation mass
      (fun w => Y j (Function.update w k true) - Y j (Function.update w k false)))
    = designExpectation mass (fun w =>
        (∑ j, Y j (Function.update w k true)) - (∑ j, Y j (Function.update w k false))) := by
  unfold designExpectation
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_sub_distrib]

/-- The overall effect is the mean over `k` of the expected total contrasts. -/
private theorem averageOverallEffect_eq_sum_totals {n : ℕ} (Y : Fin n → (Fin n → Bool) → ℝ)
    (mass : (Fin n → Bool) → ℝ) :
    averageOverallEffect Y mass = (∑ k, designExpectation mass (fun w =>
      (∑ j, Y j (Function.update w k true)) -
        (∑ j, Y j (Function.update w k false)))) / (n : ℝ) := by
  unfold averageOverallEffect averageDirectEffect averageIndirectEffect
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have h := Finset.add_sum_erase Finset.univ
    (fun j => designExpectation mass
      (fun w => Y j (Function.update w i true) - Y j (Function.update w i false)))
    (Finset.mem_univ i)
  exact h.trans (sum_expect_eq_expect_sum Y mass i)

/-- Each partial derivative is the corresponding expected total contrast over `n`. -/
private theorem deriv_eq_expect_div {n : ℕ} (Y : Fin n → (Fin n → Bool) → ℝ)
    (π : Fin n → ℝ) (k : Fin n) :
    deriv (fun p => policyMean Y (Function.update π k p)) (π k)
    = designExpectation (bernoulliWeight π) (fun w =>
        (∑ j, Y j (Function.update w k true)) -
          (∑ j, Y j (Function.update w k false))) / (n : ℝ) := by
  rw [deriv_eq_fiber_div Y π k, expect_total_eq_fiber Y π k]

/-- In a Bernoulli design, the average overall effect is the infinitesimal policy effect. -/
private theorem bernoulli_overall_eq_infinitesimal {n : ℕ} (Y : Fin n → (Fin n → Bool) → ℝ)
    (π : Fin n → ℝ) :
    averageOverallEffect Y (bernoulliWeight π) = infinitesimalPolicyEffect Y π := by
  unfold infinitesimalPolicyEffect
  rw [averageOverallEffect_eq_sum_totals]
  simp_rw [deriv_eq_expect_div Y π]
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]

/-- Without interference, the indirect effect vanishes under any masses, and under masses
summing to one the direct effect is the usual average treatment effect. -/
private theorem noInterference_effects {n : ℕ} (Y : Fin n → (Fin n → Bool) → ℝ)
    (hY : ∀ (i : Fin n) (w w' : Fin n → Bool), w i = w' i → Y i w = Y i w')
    (mass : (Fin n → Bool) → ℝ) (hsum : (∑ w, mass w) = 1) :
    averageIndirectEffect Y mass = 0 ∧
    averageDirectEffect Y mass =
      (∑ i, (Y i (fun _ => true) - Y i (fun _ => false))) / (n : ℝ) := by
  have hAIE : averageIndirectEffect Y mass = 0 := by
    unfold averageIndirectEffect designExpectation
    have hzero : ∀ i : Fin n, ∀ j ∈ Finset.univ.erase i,
        (∑ w, mass w * (Y j (Function.update w i true) - Y j (Function.update w i false))) = 0 := by
      intro i j hj
      have hji : j ≠ i := by
        simpa [Finset.mem_erase] using hj
      have hdiff : ∀ w : Fin n → Bool,
          Y j (Function.update w i true) - Y j (Function.update w i false) = 0 := by
        intro w
        have hcoord : (Function.update w i true) j = (Function.update w i false) j := by
          rw [Function.update_of_ne hji true w, Function.update_of_ne hji false w]
        exact sub_eq_zero.mpr (hY j _ _ hcoord)
      simp [hdiff]
    have hnum : (∑ i, ∑ j ∈ Finset.univ.erase i,
        (∑ w, mass w * (Y j (Function.update w i true) -
          Y j (Function.update w i false)))) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j hj
      exact hzero i j hj
    rw [hnum, zero_div]
  refine ⟨hAIE, ?_⟩
  unfold averageDirectEffect designExpectation
  have hconst : ∀ i : Fin n,
      (∑ w, mass w * (Y i (Function.update w i true) - Y i (Function.update w i false)))
        = Y i (fun _ => true) - Y i (fun _ => false) := by
    intro i
    have hdiff : ∀ w : Fin n → Bool,
        Y i (Function.update w i true) - Y i (Function.update w i false)
          = Y i (fun _ => true) - Y i (fun _ => false) := by
      intro w
      have h1 : Y i (Function.update w i true) = Y i (fun _ => true) := by
        apply hY
        rw [Function.update_self]
      have h2 : Y i (Function.update w i false) = Y i (fun _ => false) := by
        apply hY
        rw [Function.update_self]
      rw [h1, h2]
    simp_rw [hdiff]
    rw [← Finset.sum_mul, hsum, one_mul]
  simp_rw [hconst]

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
public theorem averageOverallEffect_eq_infinitesimalPolicyEffect
    (n : ℕ) (hn : 0 < n) (Y : Fin n → (Fin n → Bool) → ℝ) :
    (∀ (π : Fin n → ℝ), (∀ i, 0 < π i ∧ π i < 1) →
      averageOverallEffect Y (bernoulliWeight π) = infinitesimalPolicyEffect Y π) ∧
    ((∀ (i : Fin n) (w w' : Fin n → Bool), w i = w' i → Y i w = Y i w') →
      ∀ (mass : (Fin n → Bool) → ℝ), (∀ w, 0 ≤ mass w) → (∑ w, mass w) = 1 →
        averageIndirectEffect Y mass = 0 ∧
        averageDirectEffect Y mass =
          (∑ i, (Y i (fun _ => true) - Y i (fun _ => false))) / (n : ℝ)) := by
  have _ := hn
  refine ⟨?_, ?_⟩
  · intro π _
    exact bernoulli_overall_eq_infinitesimal Y π
  · intro hY mass _ hsum
    exact noInterference_effects Y hY mass hsum

end WantedExt.Biology.AverageCausalEffectsWanted
