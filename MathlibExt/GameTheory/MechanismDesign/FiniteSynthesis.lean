/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.StdSimplexWeights
public import MathlibExt.GameTheory.MechanismDesign.RevelationPrinciple

/-!
# Direct mechanisms as finite lottery and transfer tables

A report selects a lottery over outcomes and an expected charge for each participating agent.
Charges can be negative. Utility is expected private value less the charge; an agent compares
reports **before** the mechanism draws its outcome. A zero prior mass excludes no report.

The mechanism predicates are the existing direct-mechanism predicates applied to contracts,
not incentives checked separately for each possible random seed. Likewise, participation at
an entire type profile is evaluated before the lottery, not in every realized outcome.

## References

* V. Conitzer and T. Sandholm, *Automated mechanism design: complexity results stemming from the
  single-agent setting*, ICEC 2003, §3, Definitions 1–5. They use payments **to** the agent.
* N. Nisan, *Introduction to mechanism design (for computer scientists)*, in *Algorithmic Game
  Theory*, Cambridge University Press, 2007, §§9.3–9.4 and §9.5.6.
* R. B. Myerson, *Incentive compatibility and the bargaining problem*, Econometrica 47 (1979),
  §2, equations (5)–(6).
-/

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis

open Convexity Finset

variable {I O : Type*} {T : I → Type*}

/-- The report space is the full product of the declared type sets, not the prior's support. -/
abbrev Reports (T : I → Type*) := ∀ i, T i

/-- One entry of a direct mechanism: allocation lottery and signed expected charges. -/
abbrev Contract (I O : Type*) := StdSimplex ℝ O × (I → ℝ)

/-- A direct rule offers one contract after each report profile. -/
abbrev Rule (T : I → Type*) (O : Type*) := Reports T → Contract I O

/-- Feasibility at every profile: an outcome forbidden at that profile has zero probability. -/
def Respects (allow : Reports T → O → Prop) (f : Rule T O) : Prop :=
  ∀ r o, ¬ allow r o → (f r).1.weights o = 0

/-- Agent `i`'s utility is the lottery-weighted value of the outcomes at its true type `s`
minus its signed expected charge `c.2 i`, regardless of which report selected the contract. -/
noncomputable def payoff [Fintype O] (v : ∀ i, T i → O → ℝ) (i : I) (s : T i)
    (c : Contract I O) : ℝ := (∑ o, c.1.weights o * v i s o) - c.2 i

/-- Expected surplus equals expected benefit minus expected charge on a common finite draw
space. Several draws may represent the same allocation. -/
theorem expected_surplus_eq [Fintype O] (w : StdSimplex ℝ O) (benefit price : O → ℝ) :
    ∑ o, w.weights o * (benefit o - price o) =
      (∑ o, w.weights o * benefit o) - ∑ o, w.weights o * price o := by
  simp only [mul_sub, Finset.sum_sub_distrib]

/-- Deterministic outcome and charge rules are special cases, without any sign restriction. -/
noncomputable def diracRule (a : Reports T → O) (t : Reports T → I → ℝ) : Rule T O :=
  fun r => (StdSimplex.single (a r), t r)

/-- In a deterministic mechanism, expected utility reduces to value minus payment. -/
@[simp] theorem payoff_diracRule [Fintype O] (v : ∀ i, T i → O → ℝ) (i : I) (s : T i)
    (a : Reports T → O) (t : Reports T → I → ℝ) (r : Reports T) :
    payoff v i s (diracRule a t r) = v i s (a r) - t r i := by
  classical
  simp [payoff, diracRule, Finsupp.single_apply, ite_mul]

/-- Participation with zero outside utility at every profile, before drawing the lottery. -/
def Participates [Fintype O] (v : ∀ i, T i → O → ℝ) (f : Rule T O) : Prop :=
  ∀ i r, 0 ≤ payoff v i (r i) (f r)

/-- Average over the joint prior of the lottery-weighted outcome score plus the sum of the
weighted signed charges. Setting the charge weights to zero removes the transfer term. -/
noncomputable def objective [Fintype (Reports T)] [Fintype I] [Fintype O]
    (p : StdSimplex ℝ (Reports T)) (g : Reports T → O → ℝ)
    (w : Reports T → I → ℝ) (f : Rule T O) : ℝ :=
  ∑ r, p.weights r * ((∑ o, (f r).1.weights o * g r o) + ∑ i, w r i * (f r).2 i)

/-- Interpret a feasible, normalized allocation table and a signed charge table as a direct rule.
No condition on the prior is involved in this construction. -/
noncomputable def ruleOfRows [Fintype O] (q : Reports T → O → ℝ) (t : Reports T → I → ℝ)
    (hn : ∀ r o, 0 ≤ q r o) (hs : ∀ r, ∑ o, q r o = 1) : Rule T O :=
  fun r => (StdSimplex.ofWeights (q r) (hn r) (hs r), t r)

/-- Decoding preserves the announced probabilities and the signed expected charges. -/
theorem coordinates_ruleOfRows [Fintype O] (q : Reports T → O → ℝ) (t : Reports T → I → ℝ)
    (hn hs) (r : Reports T) :
    (∀ o, (ruleOfRows q t hn hs r).1.weights o = q r o) ∧ (ruleOfRows q t hn hs r).2 = t r :=
  ⟨fun o => StdSimplex.ofWeights_weights (q r) (hn r) (hs r) o, rfl⟩

/-- Every semantic rule, including those with irrational probabilities, is recovered from its
coordinate tables. The prior need not give every report positive probability. -/
theorem ruleOfRows_coordinates [Fintype O] (f : Rule T O) :
    ruleOfRows (fun r o => (f r).1.weights o) (fun r => (f r).2)
      (fun r => (f r).1.weights_nonneg) (fun r => (f r).1.total_of_fintype) = f := by
  funext r
  refine Prod.ext ?_ rfl
  ext o
  simp only [ruleOfRows, StdSimplex.ofWeights_weights]

/-- For nonnegative allocation rows summing to one, truth is a dominant strategy exactly when
each unilateral deviation gives at most the truthful lottery-weighted value minus charge. Both
utilities use the agent's true type, and each uses the charge at its own report profile. -/
theorem dsic_ruleOfRows_iff [DecidableEq I] [Fintype O] (v : ∀ i, T i → O → ℝ)
    (q : Reports T → O → ℝ) (t : Reports T → I → ℝ) (hn hs) :
    IsDominantStrategyIncentiveCompatible (payoff v) (ruleOfRows q t hn hs) ↔
      ∀ i (r : Reports T) (a : T i),
        (∑ o, q (Function.update r i a) o * v i (r i) o) - t (Function.update r i a) i ≤
          (∑ o, q r o * v i (r i) o) - t r i := by
  simp only [IsDominantStrategyIncentiveCompatible, payoff, ruleOfRows,
    StdSimplex.ofWeights_weights]

/-- For nonnegative allocation rows summing to one, participation with outside utility zero
means each agent's truthful charge is at most its expected value at every profile. -/
theorem participates_ruleOfRows_iff [Fintype O] (v : ∀ i, T i → O → ℝ)
    (q : Reports T → O → ℝ) (t : Reports T → I → ℝ) (hn hs) :
    Participates v (ruleOfRows q t hn hs) ↔
      ∀ i (r : Reports T), t r i ≤ ∑ o, q r o * v i (r i) o := by
  simp only [Participates, payoff, ruleOfRows, StdSimplex.ofWeights_weights, sub_nonneg]

/-- With nonnegative allocation rows summing to one, the designer's value is the prior average
of `∑ o, q r o * g r o + ∑ i, w r i * t r i`: the outcome score plus the weighted charges. -/
theorem objective_ruleOfRows [Fintype (Reports T)] [Fintype I] [Fintype O]
    (p : StdSimplex ℝ (Reports T)) (g : Reports T → O → ℝ) (w : Reports T → I → ℝ)
    (q : Reports T → O → ℝ) (t : Reports T → I → ℝ) (hn hs) :
    objective p g w (ruleOfRows q t hn hs) =
      ∑ r, p.weights r * ((∑ o, q r o * g r o) + ∑ i, w r i * t r i) := by
  simp only [objective, ruleOfRows, StdSimplex.ofWeights_weights]

/-- An outcome support restriction is a linear zero constraint, including at null reports. -/
theorem respects_ruleOfRows_iff [Fintype O] (allow : Reports T → O → Prop)
    (q : Reports T → O → ℝ) (t : Reports T → I → ℝ) (hn hs) :
    Respects allow (ruleOfRows q t hn hs) ↔ ∀ r o, ¬ allow r o → q r o = 0 := by
  simp only [Respects, ruleOfRows, StdSimplex.ofWeights_weights]

section Interim

variable [Fintype I] [DecidableEq I] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] [Fintype O]

/-- For nonnegative allocation rows summing to one, Bayesian IC means that, for each agent and
true type, the joint-prior-weighted sum of deviation payoffs on that type's fiber is at most the
truthful sum. A payoff is expected value at the true type minus the charge at the chosen report.
A zero-probability type remains available as a deviation. -/
theorem bic_ruleOfRows_iff (p : StdSimplex ℝ (Reports T)) (v : ∀ i, T i → O → ℝ)
    (q : Reports T → O → ℝ) (t : Reports T → I → ℝ) (hn hs) :
    IsBayesIncentiveCompatible p.weights p.weights_nonneg p.total_of_fintype
        (fun i r => payoff v i (r i)) (ruleOfRows q t hn hs) ↔
      ∀ i (s a : T i),
        (∑ r ∈ univ.filter (fun r : Reports T => r i = s), p.weights r *
          ((∑ o, q (Function.update r i a) o * v i (r i) o) - t (Function.update r i a) i)) ≤
        ∑ r ∈ univ.filter (fun r : Reports T => r i = s), p.weights r *
          ((∑ o, q r o * v i (r i) o) - t r i) := by
  simp only [IsBayesIncentiveCompatible, interimUtility, payoff, ruleOfRows,
    StdSimplex.ofWeights_weights]

/-- An agent participates in the interim sense if, for every own type, its truthful payoff
summed over that type's fiber with unnormalized joint-prior weights is nonnegative. -/
def InterimParticipates (p : StdSimplex ℝ (Reports T)) (v : ∀ i, T i → O → ℝ)
    (f : Rule T O) : Prop :=
  ∀ i s, 0 ≤ interimUtility p.weights (fun j r => payoff v j (r j)) i s f

/-- Interim participation is the nonnegativity of the joint-prior-weighted truthful surplus on
*each* own-type fiber. This does not impose profile-by-profile participation. -/
theorem interimParticipates_ruleOfRows_iff (p : StdSimplex ℝ (Reports T))
    (v : ∀ i, T i → O → ℝ) (q : Reports T → O → ℝ) (t : Reports T → I → ℝ) (hn hs) :
    InterimParticipates p v (ruleOfRows q t hn hs) ↔ ∀ i (s : T i),
      0 ≤ ∑ r ∈ univ.filter (fun r : Reports T => r i = s), p.weights r *
        ((∑ o, q r o * v i (r i) o) - t r i) := by
  simp only [InterimParticipates, interimUtility, payoff, ruleOfRows, StdSimplex.ofWeights_weights]

/-- Participation at each profile implies interim participation under every joint prior. -/
theorem Participates.interim {v : ∀ i, T i → O → ℝ} {f : Rule T O} (h : Participates v f)
    (p : StdSimplex ℝ (Reports T)) : InterimParticipates p v f := by
  intro i s
  exact sum_nonneg fun r _ => mul_nonneg (p.weights_nonneg _) (h i r)

/-- If an own-type fiber has zero marginal probability, its unnormalized interim utility is
zero for every utility and every outcome rule. Such a type is still an available report. -/
theorem interimUtility_eq_zero_of_zero_mass (p : StdSimplex ℝ (Reports T)) (i : I) (s : T i)
    (h : ∑ r ∈ univ.filter (fun r : Reports T => r i = s), p.weights r = 0)
    {A : Type*} (u : I → Reports T → A → ℝ) (f : Reports T → A) :
    interimUtility p.weights u i s f = 0 := by
  apply sum_eq_zero
  intro r hr
  have hz := (sum_eq_zero_iff_of_nonneg fun r _ => p.weights_nonneg r).mp h r hr
  simp [hz]

/-- For a positive marginal mass, normalizing both interim utilities changes no preference. -/
theorem conditional_le_iff (p : StdSimplex ℝ (Reports T)) (i : I) (s : T i)
    {A : Type*} (u : I → Reports T → A → ℝ) (f g : Reports T → A)
    (hm : 0 < ∑ r ∈ univ.filter (fun r : Reports T => r i = s), p.weights r) :
    let mass := ∑ r ∈ univ.filter (fun r : Reports T => r i = s), p.weights r
    interimUtility p.weights u i s f / mass ≤ interimUtility p.weights u i s g / mass ↔
      interimUtility p.weights u i s f ≤ interimUtility p.weights u i s g := by
  exact div_le_div_iff_of_pos_right hm

end Interim

end MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis
