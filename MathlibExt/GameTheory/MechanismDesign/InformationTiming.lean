/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.ExPostNash
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Ex-ante and interim constraints for a finite direct mechanism

Interim utility in this library is the contribution of a type to the unconditional expected
utility, not divided by its marginal mass. Ex-ante deviations are entire reporting plans, not
single constant reports. This makes it possible to deviate at just one type. Participation,
in contrast, compares with the outside option and can be favorable on average while unfavorable
for one type or one type profile.

Source: R. B. Myerson, “Incentive compatibility and the bargaining problem”, Econometrica 47
(1979), §2, equations (5)–(6); N. Nisan, *Algorithmic Game Theory* (2007), §9.6.1;
M. Jackson, K. Leyton-Brown and Y. Shoham, *Game Theory*, week 6, “Analyzing Bayesian Games”,
slides on ex-ante utility and the equivalent equilibrium formulation. For the ex-post and interim
participation definitions see J. P. Dickerson and M. Knittel, CMSC 498T, Lecture 10
(23 February 2022), “Individual Rationality”.
-/

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign

open Finset

variable {ι O : Type*} {Θ : ι → Type*} [Fintype ι] [DecidableEq ι]
  [∀ i, Fintype (Θ i)] [∀ i, DecidableEq (Θ i)]

/-- Ex-ante utility under the finite common prior `p` is `∑ θ, p θ * u i θ (g θ)`.
The true profile `θ` determines preferences even if the outcome is computed from other reports.
Source: Myerson (1979), §2, (5), on weighting conditional payoffs by marginal probabilities. -/
def exAnteUtility (p : (∀ j, Θ j) → ℝ) (_hp : ∀ θ, 0 ≤ p θ) (_h1 : ∑ θ, p θ = 1)
    (u : ι → (∀ j, Θ j) → O → ℝ) (i : ι) (g : (∀ j, Θ j) → O) : ℝ :=
  ∑ θ, p θ * u i θ (g θ)

/-- Ex-ante utility is the sum of the unnormalized interim utilities, including the zero
contribution of any null type. Source: Myerson (1979), §2, equation (5). -/
theorem sum_interimUtility_eq_exAnteUtility (p : (∀ j, Θ j) → ℝ)
    (hp : ∀ θ, 0 ≤ p θ) (h1 : ∑ θ, p θ = 1) (u : ι → (∀ j, Θ j) → O → ℝ) (i : ι)
    (g : (∀ j, Θ j) → O) : ∑ t, interimUtility p u i t g = exAnteUtility p hp h1 u i g := by
  exact sum_fiberwise univ (fun θ : ∀ j, Θ j ↦ θ i) (fun θ ↦ p θ * u i θ (g θ))

/-- With private values, an ex-post Nash equilibrium is a Bayesian Nash equilibrium for every
finite common prior, including correlated priors. This extends the independent-prior observation
in Nisan (2007), §9.6.1, preceding Definition 9.43. -/
theorem IsExPostNash.isBayesNash {X : ι → Type*} {u : ∀ i, Θ i → O → ℝ}
    {g : (∀ j, X j) → O} {s : ∀ i, Θ i → X i} (hs : IsExPostNash u g s)
    {p : (∀ j, Θ j) → ℝ} (hp : ∀ θ, 0 ≤ p θ) (h1 : ∑ θ, p θ = 1) :
    IsBayesNash p hp h1 (fun i θ ↦ u i (θ i)) g s := by
  intro i t a
  exact sum_le_sum fun θ _ ↦ mul_le_mul_of_nonneg_left (isExPostNash_iff.mp hs θ i a) (hp θ)

/-- A direct mechanism is ex-ante incentive compatible if, for every agent `i` and every pure
reporting plan `d : Θ i → Θ i`, reporting `d (θ i)` when the true type is `θ i` gives at most
the ex-ante utility of reporting truthfully under `p`, with all other agents truthful in both
cases. Source: Jackson, Leyton-Brown and Shoham, week 6, ex-ante formulation; Nisan (2007),
Definition 9.41, for type-contingent plans. -/
def IsExAnteIncentiveCompatible (p : (∀ j, Θ j) → ℝ) (hp : ∀ θ, 0 ≤ p θ)
    (h1 : ∑ θ, p θ = 1) (u : ι → (∀ j, Θ j) → O → ℝ) (f : (∀ j, Θ j) → O) : Prop :=
  ∀ i (d : Θ i → Θ i),
    exAnteUtility p hp h1 u i (fun θ ↦ f (Function.update θ i (d (θ i)))) ≤
      exAnteUtility p hp h1 u i f

private lemma interim_plan (p : (∀ j, Θ j) → ℝ) (u : ι → (∀ j, Θ j) → O → ℝ)
    (f : (∀ j, Θ j) → O) (i : ι) (t : Θ i) (d : Θ i → Θ i) :
    interimUtility p u i t (fun θ ↦ f (Function.update θ i (d (θ i)))) =
      interimUtility p u i t (fun θ ↦ f (Function.update θ i (d t))) := by
  apply sum_congr rfl
  intro θ hθ
  dsimp only
  rw [(mem_filter.mp hθ).2]

private lemma interim_truthful (p : (∀ j, Θ j) → ℝ) (u : ι → (∀ j, Θ j) → O → ℝ)
    (f : (∀ j, Θ j) → O) (i : ι) (t : Θ i) :
    interimUtility p u i t (fun θ ↦ f (Function.update θ i t)) = interimUtility p u i t f := by
  apply sum_congr rfl
  intro θ hθ
  dsimp only
  rw [← (mem_filter.mp hθ).2, Function.update_eq_self]

/-- Checking ex-ante deviations by complete reporting plans is equivalent to the finite
Bayesian interim constraints. For a null type both weighted interim payoffs are zero; no
conditional expectation is assigned there. Jackson, Leyton-Brown and Shoham, week 6, give
the equivalence for positive marginals. Here the weighted constraints extend it to null types;
Myerson (1979), §2, (5)–(6), supplies the positive-mass interim formulation. -/
theorem isExAnteIncentiveCompatible_iff {p : (∀ j, Θ j) → ℝ} (hp : ∀ θ, 0 ≤ p θ)
    (h1 : ∑ θ, p θ = 1) (u : ι → (∀ j, Θ j) → O → ℝ) (f : (∀ j, Θ j) → O) :
    IsExAnteIncentiveCompatible p hp h1 u f ↔ IsBayesIncentiveCompatible p hp h1 u f := by
  constructor
  · intro h i t r
    let d : Θ i → Θ i := Function.update id t r
    have hd := h i d
    rw [← sum_interimUtility_eq_exAnteUtility, ← sum_interimUtility_eq_exAnteUtility] at hd
    simp_rw [interim_plan] at hd
    have he (s : Θ i) (hs : s ≠ t) :
        interimUtility p u i s (fun θ ↦ f (Function.update θ i (d s))) =
          interimUtility p u i s f := by
      rw [show d s = s from Function.update_of_ne hs r id]
      exact interim_truthful p u f i s
    rw [← add_sum_erase _ _ (mem_univ t), ← add_sum_erase _ _ (mem_univ t)] at hd
    have hrest := sum_congr (s₁ := univ.erase t) rfl fun s hs ↦ he s (ne_of_mem_erase hs)
    rw [hrest, add_le_add_iff_right] at hd
    simpa [d] using hd
  · intro h i d
    rw [← sum_interimUtility_eq_exAnteUtility, ← sum_interimUtility_eq_exAnteUtility]
    exact sum_le_sum fun t _ ↦ (interim_plan p u f i t d).le.trans (h i t (d t))

/-- If truthful utility is nonnegative at every type profile, then each type's weighted interim
utility is nonnegative. The outside option is zero. For the participation constraints, see
Dickerson and Knittel, CMSC 498T (Spring 2022), Lecture 10, “Individual Rationality”. -/
theorem interimUtility_nonneg_of_exPost {p : (∀ j, Θ j) → ℝ} (hp : ∀ θ, 0 ≤ p θ)
    {u : ι → (∀ j, Θ j) → O → ℝ} {g : (∀ j, Θ j) → O} {i : ι}
    (h : ∀ θ, 0 ≤ u i θ (g θ)) (t : Θ i) : 0 ≤ interimUtility p u i t g :=
  sum_nonneg fun θ _ ↦ mul_nonneg (hp θ) (h θ)

/-- If the weighted interim utility of each of an agent's types is nonnegative, then its
ex-ante utility is nonnegative, including under correlated priors or priors with null types.
For the interim constraint see Dickerson and Knittel, CMSC 498T (Spring 2022), Lecture 10. -/
theorem exAnteUtility_nonneg_of_interim {p : (∀ j, Θ j) → ℝ} (hp : ∀ θ, 0 ≤ p θ)
    (h1 : ∑ θ, p θ = 1) {u : ι → (∀ j, Θ j) → O → ℝ} {g : (∀ j, Θ j) → O} {i : ι}
    (h : ∀ t, 0 ≤ interimUtility p u i t g) : 0 ≤ exAnteUtility p hp h1 u i g := by
  rw [← sum_interimUtility_eq_exAnteUtility]
  exact sum_nonneg fun t _ ↦ h t

end MathlibExt.GameTheory.MechanismDesign
