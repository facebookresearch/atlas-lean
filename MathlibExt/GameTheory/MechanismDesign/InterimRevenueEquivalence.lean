/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.VirtualWelfare

@[expose] public section

/-! # Revenue equivalence for identical interim assignments

Myerson's revenue-equivalence Corollary (Myerson 1981, §4; in the 1978 discussion paper, the
remarks after the identity (4.12)) says that, at a fixed independent prior, the seller's expected
utility from a feasible auction mechanism, hence its expected revenue when its own value is `0`,
is determined by the ex-post allocation rule `p` and the utilities of the bidders' lowest types;
Nisan (2007, Theorem 9.46) states the same for a common social choice function. This file proves
a derived strengthening of the private-values case (no revision effects, seller value `t₀ = 0`,
the setting of `integral_sum_payment_eq`): the allocation rule enters only through the *interim*
assignments `Qᵢ(s) = ∫ pᵢ(t₋ᵢ, s) dF₋ᵢ` (Myerson 1978, (4.1)), so the ex-post allocation rules of
two auctions may differ, profile by profile, as long as their interim assignments agree on each
bidder's value interval. This follows from the envelope formula (Myerson 1978, Lemma 2, (4.3)); it
is not the literal statement of either source. With Myerson's revision effects, a bidder's value
also depends on the others' signals, and expected revenue then depends on more than the interim
assignments.

`integral_sum_payment_eq_of_truthfulUtility_eq` in `VirtualWelfare` fixes one common ex-post
allocation rule; it is the instance `p₁ = p₂` of `integral_sum_payment_eq_of_interimAlloc_eqOn`.
The proofs reuse Myerson's identity `integral_sum_payment_eq`, which contains the marginalization
over the other bidders' product law. By `IsIncentiveCompatibleOn.congr`, the first auction's
interim payment rule stays incentive compatible for the second auction's interim assignment, so
the identity applies to the first auction's payments paired with the second auction's allocation
rule.

## Main results

* `IsIncentiveCompatibleOn.congr`: incentive compatibility on `[a, b]` depends only on the
  allocation and payment rules on `[a, b]`.
* `payment_eqOn_of_allocation_eqOn`: two incentive-compatible single-parameter mechanisms whose
  allocation rules agree on `[a, b]` and whose lowest types get the same utility have the same
  payment rule on `[a, b]`. Applied to interim rules, identical interim assignments and
  lowest-type utilities give the same interim payment functions.
* `integral_sum_payment_sub_eq_of_interimAlloc_eqOn` (algebraic helper): the expected revenues
  differ by the difference of the lowest types' total utilities.
* `integral_sum_payment_eq_of_interimAlloc_eqOn` (revenue equivalence for identical interim
  assignments, a derived strengthening of the private-values case of Myerson 1981, §4,
  Corollary, and of Nisan 2007, Theorem 9.46): two Bayesian incentive-compatible auctions with
  measurable `[0, 1]`-valued allocation rules, identical interim assignments and equal
  lowest-type utilities raise the same expected revenue under the same product of independent
  value laws.

## Economic side conditions

Payment rules are integrable jointly, so that expected revenue is a genuine integral, and at every
legal own report `s ∈ [aᵢ, bᵢ]`, so that interim payments are genuine expectations. As in
`integral_sum_payment_eq`, the slice condition is carried for fidelity to the model and is not
used by the proofs. In the source-facing theorem both allocation rules are measurable with values
in `[0, 1]`, so both interim assignments are genuine interim probabilities.

## References

* R. B. Myerson, "Optimal auction design", *Math. Oper. Res.* 6(1) (1981), 58–73,
  doi:10.1287/moor.6.1.58, §4 and its Corollary.
* R. B. Myerson, "Optimal auction design", Discussion Paper 362, Center for Mathematical Studies
  in Economics and Management Science, Northwestern University (1978): (4.1), Lemma 2 and its
  condition (4.3), the identities (4.10)–(4.12), and the remarks after (4.12) that the seller's
  expected utility is determined by `p` and the lowest types' utilities. Equation numbers in this
  file refer to this version.
* N. Nisan, "Introduction to mechanism design (for computer scientists)", Chapter 9 of
  N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*,
  Cambridge University Press, 2007, §9.6.3, Theorem 9.46.
-/

namespace MathlibExt.GameTheory.MechanismDesign.SingleParameter

open MeasureTheory Set

/-- **Locality of incentive compatibility.** Incentive compatibility on `[a, b]` depends only on
the allocation and payment rules on `[a, b]`. -/
theorem IsIncentiveCompatibleOn.congr {Q₁ P₁ Q₂ P₂ : ℝ → ℝ} {a b : ℝ}
    (h : IsIncentiveCompatibleOn Q₁ P₁ a b) (hQ : EqOn Q₁ Q₂ (Icc a b))
    (hP : EqOn P₁ P₂ (Icc a b)) : IsIncentiveCompatibleOn Q₂ P₂ a b := by
  intro s hs t ht
  have h' := h s hs t ht
  unfold truthfulUtility at h' ⊢
  rw [← hQ hs, ← hP hs, ← hQ ht, ← hP ht]
  exact h'

/-- **Payment equivalence for allocation rules agreeing on the value interval.** Two
single-parameter mechanisms that are incentive compatible on `[a, b]`, whose allocation rules
agree on `[a, b]` and whose lowest value `a` gets the same utility, charge the same payment at
every value in `[a, b]`. The allocation rules need not agree outside `[a, b]`. For interim rules
`interimAlloc μ pₖ i` and `interimPayment μ xₖ i` this gives the same interim payment
functions. -/
theorem payment_eqOn_of_allocation_eqOn {Q₁ P₁ Q₂ P₂ : ℝ → ℝ} {a b : ℝ}
    (h₁ : IsIncentiveCompatibleOn Q₁ P₁ a b) (h₂ : IsIncentiveCompatibleOn Q₂ P₂ a b)
    (hQ : EqOn Q₁ Q₂ (Icc a b)) (hU : truthfulUtility Q₁ P₁ a = truthfulUtility Q₂ P₂ a) :
    EqOn P₁ P₂ (Icc a b) := by
  -- Myerson's envelope formula (Myerson 1978, Lemma 2, (4.3)), applied to the second auction's
  -- payments paired with the first auction's allocation rule.
  intro t ht
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have h₂' : IsIncentiveCompatibleOn Q₁ P₂ a b := h₂.congr hQ.symm fun _ _ => rfl
  refine payment_eqOn_of_isIncentiveCompatibleOn h₁ h₂' ?_ ht
  unfold truthfulUtility at hU
  rw [← hQ ha] at hU
  linarith

/-- **Expected revenue gap from the lowest types' utilities** (algebraic helper). In the setting
of `integral_sum_payment_eq` (finitely many bidders with independent values, bidder `i`'s value
having a continuous positive density `f i` on `[a i, b i]`, `a i < b i`, integrating to `1`), let
`(p₂, x₂)` be Bayesian incentive compatible, with `p₂` measurable with values in `[0, 1]`. Let
`x₁` be a payment rule and `p₁` any rule such that the pair of interim rules
`(interimAlloc μ p₁ i, interimPayment μ x₁ i)` is incentive compatible on every `[a i, b i]`.
Here `interimAlloc μ p₁ i` is only the totalized integral (zero on a nonintegrable slice), not
assumed to be a probability; it is assumed to agree on `[a i, b i]` with the interim assignment of
`p₂`. As economic side conditions both payment rules are integrable jointly and at every legal
own-report slice. Then the expected revenues differ by the difference of the lowest types' total
utilities: `∫ ∑ᵢ x₁ - ∫ ∑ᵢ x₂ = ∑ᵢ U₂ᵢ(a i) - ∑ᵢ U₁ᵢ(a i)`. -/
theorem integral_sum_payment_sub_eq_of_interimAlloc_eqOn {ι : Type*} [Fintype ι]
    [DecidableEq ι] (f : ι → ℝ → ℝ) (a b : ι → ℝ) (hab : ∀ i, a i < b i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc (a i) (b i)))
    (hfpos : ∀ i, ∀ t ∈ Icc (a i) (b i), 0 < f i t) (hf1 : ∀ i, ∫ t in a i..b i, f i t = 1)
    {p₁ p₂ x₁ x₂ : (ι → ℝ) → ι → ℝ} (hpm₂ : ∀ i, Measurable fun t => p₂ t i)
    (hp₂ : ∀ t i, p₂ t i ∈ Icc (0 : ℝ) 1)
    (hx₁ : ∀ i, Integrable (fun t => x₁ t i) (Measure.pi (valueLaw f a b)))
    (hx₂ : ∀ i, Integrable (fun t => x₂ t i) (Measure.pi (valueLaw f a b)))
    (hxs₁ : ∀ i, ∀ s ∈ Icc (a i) (b i), Integrable (fun t => x₁ (Function.update t i s) i)
      (Measure.pi (valueLaw f a b)))
    (hxs₂ : ∀ i, ∀ s ∈ Icc (a i) (b i), Integrable (fun t => x₂ (Function.update t i s) i)
      (Measure.pi (valueLaw f a b)))
    (hIC₁ : ∀ i, IsIncentiveCompatibleOn (interimAlloc (Measure.pi (valueLaw f a b)) p₁ i)
      (interimPayment (Measure.pi (valueLaw f a b)) x₁ i) (a i) (b i))
    (hIC₂ : ∀ i, IsIncentiveCompatibleOn (interimAlloc (Measure.pi (valueLaw f a b)) p₂ i)
      (interimPayment (Measure.pi (valueLaw f a b)) x₂ i) (a i) (b i))
    (hQ : ∀ i, EqOn (interimAlloc (Measure.pi (valueLaw f a b)) p₁ i)
      (interimAlloc (Measure.pi (valueLaw f a b)) p₂ i) (Icc (a i) (b i))) :
    ∫ t, ∑ i, x₁ t i ∂(Measure.pi (valueLaw f a b)) -
        ∫ t, ∑ i, x₂ t i ∂(Measure.pi (valueLaw f a b)) =
      ∑ i, truthfulUtility (interimAlloc (Measure.pi (valueLaw f a b)) p₂ i)
          (interimPayment (Measure.pi (valueLaw f a b)) x₂ i) (a i) -
        ∑ i, truthfulUtility (interimAlloc (Measure.pi (valueLaw f a b)) p₁ i)
          (interimPayment (Measure.pi (valueLaw f a b)) x₁ i) (a i) := by
  -- The first auction's payments are incentive compatible for the second auction's
  -- allocation rule, so Myerson's identity applies to the pair `(p₂, x₁)`.
  have hIC₁' : ∀ i, IsIncentiveCompatibleOn (interimAlloc (Measure.pi (valueLaw f a b)) p₂ i)
      (interimPayment (Measure.pi (valueLaw f a b)) x₁ i) (a i) (b i) :=
    fun i => (hIC₁ i).congr (hQ i) fun _ _ => rfl
  have h₁ := integral_sum_payment_eq f a b hab hfc hfpos hf1 hpm₂ hp₂ hx₁ hxs₁ hIC₁'
  have h₂ := integral_sum_payment_eq f a b hab hfc hfpos hf1 hpm₂ hp₂ hx₂ hxs₂ hIC₂
  have hU : ∀ i, truthfulUtility (interimAlloc (Measure.pi (valueLaw f a b)) p₂ i)
      (interimPayment (Measure.pi (valueLaw f a b)) x₁ i) (a i) =
      truthfulUtility (interimAlloc (Measure.pi (valueLaw f a b)) p₁ i)
        (interimPayment (Measure.pi (valueLaw f a b)) x₁ i) (a i) := by
    intro i
    unfold truthfulUtility
    rw [hQ i ⟨le_rfl, (hab i).le⟩]
  rw [h₁, h₂]
  simp only [hU]
  ring

/-- **Revenue equivalence for identical interim assignments** (a derived strengthening of the
private-values case of Myerson 1981, §4, Corollary, and of Nisan 2007, Theorem 9.46, which fix
a common ex-post allocation rule). Values are private (no revision effects) and the seller's
value is `0`, as in `integral_sum_payment_eq`. Finitely many bidders have independent values,
bidder `i`'s value having a continuous positive density `f i` on `[a i, b i]`, `a i < b i`,
integrating to `1`; both auctions are evaluated under this one product law. Both allocation
rules `p₁` and `p₂` are measurable with values in `[0, 1]` at every profile, so their interim
assignments are genuine interim probabilities. Both auctions are Bayesian incentive compatible on
every `[a i, b i]`, their interim assignments agree on every `[a i, b i]`, and every bidder's
lowest type gets the same interim utility in both. As economic side conditions both payment rules
are integrable jointly and at every legal own-report slice. Then the two auctions raise the same
expected revenue, even when their ex-post allocation rules differ. Single-item feasibility
`∑ i, pₖ t i ≤ 1` is not needed; in particular the theorem covers feasible single-item
auctions. -/
theorem integral_sum_payment_eq_of_interimAlloc_eqOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℝ → ℝ) (a b : ι → ℝ) (hab : ∀ i, a i < b i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc (a i) (b i)))
    (hfpos : ∀ i, ∀ t ∈ Icc (a i) (b i), 0 < f i t) (hf1 : ∀ i, ∫ t in a i..b i, f i t = 1)
    {p₁ p₂ x₁ x₂ : (ι → ℝ) → ι → ℝ} (_hpm₁ : ∀ i, Measurable fun t => p₁ t i)
    (_hp₁ : ∀ t i, p₁ t i ∈ Icc (0 : ℝ) 1) (hpm₂ : ∀ i, Measurable fun t => p₂ t i)
    (hp₂ : ∀ t i, p₂ t i ∈ Icc (0 : ℝ) 1)
    (hx₁ : ∀ i, Integrable (fun t => x₁ t i) (Measure.pi (valueLaw f a b)))
    (hx₂ : ∀ i, Integrable (fun t => x₂ t i) (Measure.pi (valueLaw f a b)))
    (hxs₁ : ∀ i, ∀ s ∈ Icc (a i) (b i), Integrable (fun t => x₁ (Function.update t i s) i)
      (Measure.pi (valueLaw f a b)))
    (hxs₂ : ∀ i, ∀ s ∈ Icc (a i) (b i), Integrable (fun t => x₂ (Function.update t i s) i)
      (Measure.pi (valueLaw f a b)))
    (hIC₁ : ∀ i, IsIncentiveCompatibleOn (interimAlloc (Measure.pi (valueLaw f a b)) p₁ i)
      (interimPayment (Measure.pi (valueLaw f a b)) x₁ i) (a i) (b i))
    (hIC₂ : ∀ i, IsIncentiveCompatibleOn (interimAlloc (Measure.pi (valueLaw f a b)) p₂ i)
      (interimPayment (Measure.pi (valueLaw f a b)) x₂ i) (a i) (b i))
    (hQ : ∀ i, EqOn (interimAlloc (Measure.pi (valueLaw f a b)) p₁ i)
      (interimAlloc (Measure.pi (valueLaw f a b)) p₂ i) (Icc (a i) (b i)))
    (hU : ∀ i, truthfulUtility (interimAlloc (Measure.pi (valueLaw f a b)) p₁ i)
        (interimPayment (Measure.pi (valueLaw f a b)) x₁ i) (a i) =
      truthfulUtility (interimAlloc (Measure.pi (valueLaw f a b)) p₂ i)
        (interimPayment (Measure.pi (valueLaw f a b)) x₂ i) (a i)) :
    ∫ t, ∑ i, x₁ t i ∂(Measure.pi (valueLaw f a b)) =
      ∫ t, ∑ i, x₂ t i ∂(Measure.pi (valueLaw f a b)) := by
  -- The measurability and `[0, 1]` hypotheses on `p₁` qualify the statement and are not needed
  -- here; the slice hypotheses `hxs₁`, `hxs₂` are only passed on, as `integral_sum_payment_eq`
  -- carries them for the model.
  have h := integral_sum_payment_sub_eq_of_interimAlloc_eqOn f a b hab hfc hfpos hf1 hpm₂ hp₂
    hx₁ hx₂ hxs₁ hxs₂ hIC₁ hIC₂ hQ
  simp only [hU, sub_self] at h
  exact sub_eq_zero.1 h

end MathlibExt.GameTheory.MechanismDesign.SingleParameter
