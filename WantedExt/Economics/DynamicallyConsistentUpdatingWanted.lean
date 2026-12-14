/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Order.SetNotation
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Dynamically consistent Bayesian update rules for multiple priors

A maxmin expected utility preference evaluates an act by the worst expected utility over a
convex set of priors. After an event `E` is observed, a *Bayesian* update rule replaces that
set by a set of Bayesian conditionals of some of its members, keeping the utility index.
Dynamic consistency asks that an act optimal before the event stay optimal after it, among
the feasible acts that agree with it off the event.

The theorem states that a Bayesian update rule is dynamically consistent exactly when, at
every choice problem, the conditional evaluation of the chosen act is attained at the
conditional of a prior under which that act already beat every such alternative.

Source: E. Hanany and P. Klibanoff, [*Updating preferences with multiple
priors*][hanany2007updating], §2.1 (the Anscombe–Aumann framework, `P^W`, `P^MEU`,
`N(≿)`, `Δ(E)`, Bayesian conditionals, feasible sets, quadruples and update rules,
Definitions 1–2 with footnote 9) and §2.2 (Axiom DC, Definitions 3–4, Proposition 1).
The source writes the preference as `⊵`.
-/

@[expose] public section

namespace WantedExt.Economics.DynamicallyConsistentUpdatingWanted

open Set

variable {S X : Type*}

/-- An act assigns a lottery to each state. Measurability with respect to the algebra `Σ`,
and boundedness, are carried by `IsAct` rather than by the type.

Source: E. Hanany and P. Klibanoff, [*Updating preferences with multiple
priors*][hanany2007updating], §2.1. -/
abbrev Act (S X : Type*) := S → X

/-- `splice E f h` is the act `f E h` of the source: `f` on `E` and `h` off `E`.

Source: E. Hanany and P. Klibanoff, [*Updating preferences with multiple
priors*][hanany2007updating], §2.1. -/
def splice [DecidablePred (· ∈ (univ : Set S))] (E : Set S) [DecidablePred (· ∈ E)]
    (f h : Act S X) : Act S X := fun s => if s ∈ E then f s else h s

/-- The data of a maxmin expected utility preference: a utility index `u` on lotteries and a
set `C` of priors, each prior given as an expectation operator on real-valued state functions
so that finite additivity needs no measure-theoretic machinery. `evalMEU u C f` is the
source's `min_{q ∈ C} ∫ u ∘ f dq`, written as an infimum.

Source: E. Hanany and P. Klibanoff, [*Updating preferences with multiple
priors*][hanany2007updating], §2.1, the representation of a nondegenerate maxmin expected
utility preference, with `C` compact convex and unique and `u` unique up to positive affine
transformations. -/
structure MEU (S X : Type*) where
  /-- The von Neumann–Morgenstern utility index on lotteries. -/
  u : X → ℝ
  /-- The priors, as expectation operators on bounded state functions. -/
  C : Set ((S → ℝ) → ℝ)
  /-- The source's `C` is nonempty. -/
  C_nonempty : C.Nonempty

/-- The maxmin value of an act: the infimum over the priors of the expected utility.

Source: E. Hanany and P. Klibanoff, [*Updating preferences with multiple
priors*][hanany2007updating], §2.1, the displayed representation. -/
noncomputable def MEU.value (m : MEU S X) (f : Act S X) : ℝ :=
  ⨅ q : m.C, (q : (S → ℝ) → ℝ) (fun s => m.u (f s))

/-- The preference represented by `m`: `f ≿ g` when the maxmin value of `f` is at least that
of `g`.

Source: E. Hanany and P. Klibanoff, [*Updating preferences with multiple
priors*][hanany2007updating], §2.1. -/
def MEU.pref (m : MEU S X) (f g : Act S X) : Prop := m.value g ≤ m.value f

/-- A conditioning datum: a prior `q`, an event `E` and the Bayesian conditional `qE` of `q`
on `E`. The defining identity is the source's Bayesian conditional, written here as the
requirement that `qE` rescale the restriction of `q` to `E` by `q E`, which is positive.

Source: E. Hanany and P. Klibanoff, [*Updating preferences with multiple
priors*][hanany2007updating], §2.1, Bayesian conditionals and `Δ(E)`. -/
def IsBayesConditional (E : Set S) [DecidablePred (· ∈ E)]
    (q qE : (S → ℝ) → ℝ) : Prop :=
  0 < q (fun s => if s ∈ E then 1 else 0) ∧
    ∀ φ : S → ℝ, qE φ * q (fun s => if s ∈ E then 1 else 0)
      = q (fun s => if s ∈ E then φ s else 0)

/-- `E` is of positive probability under every prior of `m`: the source's `N(≿)`.

Source: E. Hanany and P. Klibanoff, [*Updating preferences with multiple
priors*][hanany2007updating], §2.1. -/
def MEU.IsNonNull (m : MEU S X) (E : Set S) [DecidablePred (· ∈ E)] : Prop :=
  ∀ q ∈ m.C, 0 < q (fun s => if s ∈ E then 1 else 0)

/-- A choice problem: the source's quadruple `(≿, E, g, B)` of a preference, a non-null event,
a feasible set `B` and an act `g` optimal in `B`. The source takes `B` nonempty convex and
compact; convexity and compactness are carried by `B_convexCompact`, left abstract here.

Source: E. Hanany and P. Klibanoff, [*Updating preferences with multiple
priors*][hanany2007updating], §2.1, the set `T` and `ℬ`. -/
structure Problem (S X : Type*) where
  /-- The ex ante preference. -/
  m : MEU S X
  /-- The conditioning event. -/
  E : Set S
  /-- Decidability of membership in `E`, so that acts can be spliced. -/
  dec : DecidablePred (· ∈ E)
  /-- `E` is non-null. -/
  nonNull : @MEU.IsNonNull S X m E dec
  /-- The feasible set. -/
  B : Set (Act S X)
  /-- The source asks that `B` be nonempty, convex and compact; this carries that hypothesis. -/
  B_convexCompact : Prop
  /-- The chosen act. -/
  g : Act S X
  /-- The chosen act is feasible. -/
  g_mem : g ∈ B
  /-- The chosen act is optimal in `B`. -/
  g_optimal : ∀ f ∈ B, m.pref g f

attribute [instance] Problem.dec

/-- The priors under which the chosen act beat every feasible act agreeing with it off `E`:
the source's `Q_{E,g,B}`.

Source: E. Hanany and P. Klibanoff, [*Updating preferences with multiple
priors*][hanany2007updating], §2.2, the display defining `Q_{E,g,B}`. -/
def Problem.supportingPriors (P : Problem S X) : Set ((S → ℝ) → ℝ) :=
  {q ∈ P.m.C | ∀ f ∈ P.B, (∀ s ∉ P.E, f s = P.g s) →
    q (fun s => P.m.u (f s)) ≤ q (fun s => P.m.u (P.g s))}

/-- The Bayesian conditionals on `E` of the supporting priors: the source's `Q^E_{E,g,B}`.

Source: E. Hanany and P. Klibanoff, [*Updating preferences with multiple
priors*][hanany2007updating], §2.2. -/
def Problem.conditionedSupportingPriors (P : Problem S X) : Set ((S → ℝ) → ℝ) :=
  {qE | ∃ q ∈ P.supportingPriors, IsBayesConditional P.E q qE}

/-- An update rule assigns to each choice problem a posterior preference.

Source: E. Hanany and P. Klibanoff, [*Updating preferences with multiple
priors*][hanany2007updating], §2.1, Definition 1: a function `U : T → P^W`. -/
abbrev UpdateRule (S X : Type*) := Problem S X → MEU S X

/-- A *Bayesian* update rule: the posterior keeps the utility index and its priors are
Bayesian conditionals of the ex ante priors. The source also asks that the posterior set be
nonempty, closed and convex; `posterior_regular` carries that.

Source: E. Hanany and P. Klibanoff, [*Updating preferences with multiple
priors*][hanany2007updating], §2.1, Definition 2 with footnote 9, the class `𝒰^Bayes`. -/
def IsBayesRule (U : UpdateRule S X) : Prop :=
  ∀ P : Problem S X,
    (U P).u = P.m.u ∧
      (∀ qE ∈ (U P).C, ∃ q ∈ P.m.C, IsBayesConditional P.E q qE)

/-- **Dynamic consistency.** The chosen act stays optimal after conditioning, among the
feasible acts that agree with it off the event.

Source: E. Hanany and P. Klibanoff, [*Updating preferences with multiple
priors*][hanany2007updating], §2.2, Axiom DC. -/
def IsDynamicallyConsistent (U : UpdateRule S X) : Prop :=
  ∀ P : Problem S X, ∀ f ∈ P.B, (∀ s ∉ P.E, f s = P.g s) → (U P).pref P.g f

/-- **Proposition 1 of the source.** A Bayesian update rule is dynamically consistent if and
only if, at every choice problem, some conditional of a supporting prior attains the
posterior evaluation of the chosen act: the source's

`Q^E_{E,g,B} ∩ arg min_{q ∈ C_{E,g,B}} ∫ u ∘ g dq ≠ ∅`.

The minimizing set is written out as the posterior priors at which the expected utility of
`g` equals the posterior value of `g`.

Source: E. Hanany and P. Klibanoff, [*Updating preferences with multiple
priors*][hanany2007updating], §2.2, Definitions 3–4 and Proposition 1. The source's proof is
in Appendix B.1 and its converse uses the separation argument of its Lemma 3; neither is
stated here. -/
theorem_wanted dynamicallyConsistent_iff_supportingPrior_attains
    (U : UpdateRule S X) (hU : IsBayesRule U) :
    IsDynamicallyConsistent U ↔
      ∀ P : Problem S X,
        (P.conditionedSupportingPriors ∩
          {qE ∈ (U P).C | qE (fun s => (U P).u (P.g s)) = (U P).value P.g}).Nonempty

end WantedExt.Economics.DynamicallyConsistentUpdatingWanted
