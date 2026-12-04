/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.RevelationPrinciple
public import MathlibExt.GameTheory.MechanismDesign.VCG

/-!
# VCG mechanisms on a private-type domain

`VCG.IsIncentiveCompatible` quantifies over all real valuation profiles. In many models an
agent's valuation is determined by a private type `θᵢ : Θ i` through a fixed map
`val i θᵢ : A → ℝ`, and a direct mechanism asks for types. This file restricts the VCG theorem
to such a domain and states the result with the existing predicate
`IsDominantStrategyIncentiveCompatible`, applied to the outcome "alternative and payment
vector" with quasi-linear utility `val i θᵢ a - p i`. The type sets `Θ i` may differ across
agents, and the deviation set is every report `θᵢ' : Θ i`.

Ex-post individual rationality is the companion requirement with outside utility `0`: at every
type profile each truthful agent gets a nonnegative utility. It is stated for an arbitrary
outcome set and utility, like the incentive predicate, and specialized here to the
quasi-linear outcome.

## Main results

* `VCG.isIncentiveCompatible_iff`: on the full valuation domain (`Θ i = A → ℝ`, `val i w = w`),
  `VCG.IsIncentiveCompatible` is `IsDominantStrategyIncentiveCompatible` for the paired
  alternative and payment rule.
* `VCG.isDominantStrategyIncentiveCompatible_ofTypes`: an incentive-compatible mechanism stays
  dominant-strategy incentive compatible on every type domain, for every report.
* `VCG.isDominantStrategyIncentiveCompatible_groves`: the VCG theorem on a type domain
  (Nisan 2007, Theorem 9.17).
* `VCG.isExPostIndividuallyRational_clarke`: with Clarke pivot payments and nonnegative
  valuations, VCG is ex-post individually rational on every type domain (Nisan 2007,
  Lemma 9.20).

## References

* N. Nisan, "Introduction to mechanism design (for computer scientists)", Chapter 9 of
  N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*,
  Cambridge University Press, 2007, §9.3.3, Definitions 9.15 and 9.16, Theorem 9.17 and
  Lemma 9.20.
-/

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign

variable {ι : Type*} {Θ : ι → Type*} {O : Type*}

/-- **Ex-post individual rationality.** In the direct mechanism `f`, with private-value
utilities `u i θᵢ o` and outside utility `0`, every agent reporting truthfully gets a
nonnegative utility at every type profile. -/
def IsExPostIndividuallyRational (u : ∀ i, Θ i → O → ℝ) (f : (∀ i, Θ i) → O) : Prop :=
  ∀ i (θ : ∀ j, Θ j), 0 ≤ u i (θ i) (f θ)

namespace VCG

variable {A : Type*}

/-- **Valuations of a type profile.** Agent `i` of type `θ i` has the valuation `val i (θ i)`. -/
def ofTypes (val : ∀ i, Θ i → A → ℝ) (θ : ∀ i, Θ i) : ι → A → ℝ := fun i => val i (θ i)

/-- **Quasi-linear utility of a type.** Agent `i` of type `θᵢ` values the outcome `o`, an
alternative `o.1` and a payment vector `o.2`, at `val i θᵢ o.1 - o.2 i`. -/
def quasilinear (val : ∀ i, Θ i → A → ℝ) (i : ι) (θi : Θ i) (o : A × (ι → ℝ)) : ℝ :=
  val i θi o.1 - o.2 i

/-- **The direct mechanism on types.** Agents report types; the mechanism with alternative rule
`F` and payment rule `P` on valuation profiles is run on the reported valuations. -/
def direct (F : (ι → A → ℝ) → A) (P : (ι → A → ℝ) → ι → ℝ) (val : ∀ i, Θ i → A → ℝ)
    (θ : ∀ i, Θ i) : A × (ι → ℝ) :=
  (F (ofTypes val θ), P (ofTypes val θ))

variable [DecidableEq ι]

/-- **One report changes one valuation.** Replacing agent `i`'s type by the report `θi'`
replaces its valuation by `val i θi'` and leaves the other valuations unchanged. -/
theorem ofTypes_update (val : ∀ i, Θ i → A → ℝ) (θ : ∀ i, Θ i) (i : ι) (θi' : Θ i) :
    ofTypes val (Function.update θ i θi') = Function.update (ofTypes val θ) i (val i θi') := by
  funext j
  by_cases h : j = i
  · subst h; simp [ofTypes]
  · simp [ofTypes, Function.update_of_ne h]

/-- **Comparison with the direct-mechanism predicate.** On the full valuation domain, where an
agent's type is its valuation, `IsIncentiveCompatible F P` is dominant-strategy incentive
compatibility of the paired rule `v ↦ (F v, P v)`. -/
theorem isIncentiveCompatible_iff {F : (ι → A → ℝ) → A} {P : (ι → A → ℝ) → ι → ℝ} :
    IsIncentiveCompatible F P ↔
      IsDominantStrategyIncentiveCompatible
        (quasilinear (Θ := fun _ : ι => A → ℝ) fun _ w => w) fun v => (F v, P v) :=
  Iff.rfl

/-- **Restriction to a type domain.** A mechanism that is incentive compatible over all real
valuations is dominant-strategy incentive compatible on every type domain: no agent gains by
any report `θi' : Θ i`, whatever the others report. -/
theorem isDominantStrategyIncentiveCompatible_ofTypes {F : (ι → A → ℝ) → A}
    {P : (ι → A → ℝ) → ι → ℝ} (hF : IsIncentiveCompatible F P) (val : ∀ i, Θ i → A → ℝ) :
    IsDominantStrategyIncentiveCompatible (quasilinear val) (direct F P val) := by
  intro i θ θi'
  have h := hF i (ofTypes val θ) (val i θi')
  rw [← ofTypes_update] at h
  exact h

/-- **The VCG theorem on a type domain.** A mechanism choosing a welfare-maximizing alternative
and charging Groves payments with pivot terms independent of the own report is
dominant-strategy incentive compatible on every type domain (Nisan 2007, Theorem 9.17). -/
theorem isDominantStrategyIncentiveCompatible_groves [Fintype ι] {F : (ι → A → ℝ) → A}
    {h : ι → (ι → A → ℝ) → ℝ} (hF : ∀ v a, welfare v a ≤ welfare v (F v))
    (hh : IndependentOfOwn h) (val : ∀ i, Θ i → A → ℝ) :
    IsDominantStrategyIncentiveCompatible (quasilinear val) (direct F (grovesPayment F h) val) :=
  isDominantStrategyIncentiveCompatible_ofTypes (isIncentiveCompatible_groves hF hh) val

/-- **Ex-post individual rationality of VCG with Clarke pivot payments.** If `F` maximizes the
welfare at every valuation profile and every type has nonnegative values, every truthful agent
gets a nonnegative utility at every type profile (Nisan 2007, Lemma 9.20). -/
theorem isExPostIndividuallyRational_clarke [Fintype ι] [Fintype A] [Nonempty A]
    {F : (ι → A → ℝ) → A} (hF : ∀ v a, welfare v a ≤ welfare v (F v))
    {val : ∀ i, Θ i → A → ℝ} (hval : ∀ i θi a, 0 ≤ val i θi a) :
    IsExPostIndividuallyRational (quasilinear val) (direct F (grovesPayment F clarkePivot) val) :=
  fun i θ => clarke_utility_nonneg (hF _) (fun j a => hval j (θ j) a) i

end VCG

end MathlibExt.GameTheory.MechanismDesign
