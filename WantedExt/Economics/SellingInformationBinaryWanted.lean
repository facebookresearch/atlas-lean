/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.WithDensity
public import WantedExt.Economics.SellingExperimentsToPrivatelyInformedBuyerWanted
import all WantedExt.Economics.SellingExperimentsToPrivatelyInformedBuyerWanted

/-!
# Selling information with binary states and actions

The binary environment of selling experiments to a privately informed buyer
(`sellingInformationWithBinaryStatesAndActions`): two states, two actions, payoffs
`u₁₁ = u₁ > 0`, `u₂₂ = u₂ > 0` and `u₁₂ = u₂₁ = 0`, types `θ = Pr(ω = ω₁) ∈ [0, 1]`, the
indifferent type, binary experiments, two types with congruence and the information the low type
receives, a continuum of types, and concentrated experiments described by `q = π₁u₁ - π₂u₂`.
The indifferent type, the value of a binary experiment and the description of concentrated
experiments by `q` are stated separately.

## References

* [D. Bergemann, A. Bonatti and A. Smolin, *The design and price of information*
  (Section III)][bergemann2018design]
-/

@[expose] public section

open MeasureTheory Convexity unitInterval
open scoped ENNReal

namespace WantedExt.Economics.SellingInformationBinary

open WantedExt.Economics.SellingExperimentsToPrivatelyInformedBuyer

noncomputable section

structure BinarySellingData where
  payoff : Fin 2 → Fin 2 → ℝ
  typeBelief : unitInterval ≃ₜ Belief 2
  indifferentType : ℝ
  binaryExperiment : unitInterval → unitInterval → Experiment 2
  IsBinary : unitInterval → unitInterval → Prop
  model : ProbabilityMeasure (Belief 2) → SellingExperimentsData 2 2
  IsTwoTypes : ProbabilityMeasure (Belief 2) → unitInterval → unitInterval → ℝ → Prop
  IsCongruent : unitInterval → unitInterval → Prop
  IsNoncongruent : unitInterval → unitInterval → Prop
  ReceivesNoInformation : ProbabilityMeasure (Belief 2) → (M : Menu 2) →
    (Belief 2 → Option M.experiments) → unitInterval → Prop
  ReceivesCompleteInformation : ProbabilityMeasure (Belief 2) → (M : Menu 2) →
    (Belief 2 → Option M.experiments) → unitInterval → Prop
  ReceivesPartialInformation : ProbabilityMeasure (Belief 2) → (M : Menu 2) →
    (Belief 2 → Option M.experiments) → unitInterval → Prop
  HasDensity : ProbabilityMeasure (Belief 2) → (unitInterval → ℝ≥0∞) → Prop
  IsConcentrated : unitInterval → unitInterval → Prop
  concentratedExperiment : ℝ → Experiment 2
  concentratedMenus : Set (unitInterval → ℝ)
  concentratedMenuExperiment : (unitInterval → ℝ) → unitInterval → Experiment 2

/-- **Selling information with binary states and actions.** Fix payoffs $u_1, u_2 > 0$. The
binary environment of the model of selling experiments to a privately informed buyer, with
states $\omega_1, \omega_2$ and actions $a_1, a_2$, consists of the following data.

* The payoff matrix is diagonal, with $u_{11} = u_1$ and $u_{22} = u_2$, so $u_{12} = u_{21} = 0$.
* A type $\theta \in [0, 1]$ is identified with the belief that gives probability $\theta$ to
  $\omega_1$ and $1 - \theta$ to $\omega_2$; this is a homeomorphism from $[0, 1]$ onto the
  beliefs.
* The indifferent type is $\theta^* = u_2 / (u_1 + u_2)$.
* For $\pi_1, \pi_2 \in [0, 1]$, the binary experiment $E(\pi_1, \pi_2)$ has two signals
  $s_1, s_2$: in state $\omega_1$ it sends $s_1$ with probability $\pi_{11} = \pi_1$ and $s_2$
  with probability $1 - \pi_1$, and in state $\omega_2$ it sends $s_2$ with probability
  $\pi_{22} = \pi_2$ and $s_1$ with probability $1 - \pi_2$. The pair $(\pi_1, \pi_2)$ is binary
  when $\pi_1 + \pi_2 \ge 1$.
* For a distribution $F$ of types over the beliefs, the model is the model of selling
  experiments to a privately informed buyer with two states, two actions, the payoff matrix
  above and the type distribution $F$; write $V(E, \theta)$ for its value of an experiment $E$
  at the belief of $\theta$, and $\bar E$ for its fully informative experiment.
* Two types: $F$, $\theta^H$, $\theta^L$ and $\gamma$ form a two-type setting if
  $\gamma \in (0, 1)$, $F = \gamma\,\delta_{\theta^H} + (1 - \gamma)\,\delta_{\theta^L}$ with the
  Dirac measures at the beliefs of $\theta^H$ and $\theta^L$ (the type is $\theta^H$ with
  probability $\gamma$ and $\theta^L$ otherwise), $V(\bar E, \theta^H) > V(\bar E, \theta^L)$ and
  $\theta^H > \theta^*$. The types are congruent if $\theta^* < \theta^H < \theta^L$, and
  noncongruent if $\theta^L < \theta^* < \theta^H$.
* For a menu $M$ and a choice rule $c$ of $M$ in the model for $F$, type $\theta$ receives no
  information if $c$ gives it no purchase or an experiment $E$ with $V(E, \theta) = 0$;
  complete information if $c$ gives it $\bar E$; and partial information if neither holds. Each
  of the three requires $c$ to be a choice rule of $M$.
* A continuum of types: $F$ has density $f$ if $f : [0, 1] \to [0, \infty]$ is measurable and
  $F$ is the image, under the identification of types with beliefs, of the measure with density
  $f$ with respect to Lebesgue measure on $[0, 1]$.
* The pair $(\pi_1, \pi_2)$ is concentrated if $\pi_1 = 1$ or $\pi_2 = 1$. For $q \in \mathbb{R}$,
  the concentrated experiment $E(q)$ is $E(\pi_1, \pi_2)$ with $\pi_1 = (q + u_2) / u_1$ and
  $\pi_2 = (u_1 - q) / u_2$, each projected onto $[0, 1]$.
* A menu of concentrated experiments is a measurable $q : [0, 1] \to \mathbb{R}$ with values in
  $[-u_2, u_1]$; under it, type $\theta$ gets the experiment $E(q(\theta))$.

The hypotheses $u_1, u_2 > 0$ are those of the setting; the data do not use them.

Source: [D. Bergemann, A. Bonatti and A. Smolin, *The design and price of information*, American
Economic Review 108(1) (2018), read in the journal's typeset PDF posted by the first author
(Section III, the binary environment and the indifferent type (13), p. 14; Section III.A,
binary experiments (14), p. 15; Section III.B, the two-type setting with (16) and congruence,
p. 16; Section III.C, the continuum of types and the parametrization by $q$,
p. 21)][bergemann2018design]. The normalization $u_{12} = u_{21} = 0$ is the one the source
adopts without loss of generality; the source's (16) is the weak inequality
$V(\bar E, \theta^H) \ge V(\bar E, \theta^L)$. -/
def_wanted sellingInformationWithBinaryStatesAndActions (u₁ u₂ : ℝ) (_hu₁ : 0 < u₁)
    (_hu₂ : 0 < u₂) : BinarySellingData :=
  let u : Fin 2 → Fin 2 → ℝ := Matrix.diagonal ![u₁, u₂]
  let belief : unitInterval ≃ₜ Belief 2 := symmHomeomorph.trans StdSimplex.homeomorphI.symm
  let indifferent : ℝ := u₂ / (u₁ + u₂)
  let experiment : unitInterval → unitInterval → Experiment 2 := fun π₁ π₂ =>
    ⟨2, ![StdSimplex.homeomorphI.symm (σ π₁), StdSimplex.homeomorphI.symm π₂]⟩
  let model : ProbabilityMeasure (Belief 2) → SellingExperimentsData 2 2 := fun F =>
    (❰sellingExperimentsToPrivatelyInformedBuyer❱ 2 2 u F).1
  let noInformation (F : ProbabilityMeasure (Belief 2)) (M : Menu 2)
      (c : Belief 2 → Option M.experiments) (θ : unitInterval) : Prop :=
    c (belief θ) = none ∨ ∃ E, c (belief θ) = some E ∧ (model F).value E (belief θ) = 0
  let completeInformation (F : ProbabilityMeasure (Belief 2)) (M : Menu 2)
      (c : Belief 2 → Option M.experiments) (θ : unitInterval) : Prop :=
    ∃ E, c (belief θ) = some E ∧ (E : Experiment 2) = (model F).fullyInformative
  let concentrated : ℝ → Experiment 2 := fun q =>
    experiment (Set.projIcc 0 1 zero_le_one ((q + u₂) / u₁))
      (Set.projIcc 0 1 zero_le_one ((u₁ - q) / u₂))
  { payoff := u
    typeBelief := belief
    indifferentType := indifferent
    binaryExperiment := experiment
    IsBinary := fun π₁ π₂ => 1 ≤ (π₁ : ℝ) + π₂
    model := model
    IsTwoTypes := fun F θH θL γ => γ ∈ Set.Ioo 0 1 ∧
      (F : Measure (Belief 2)) = ENNReal.ofReal γ • Measure.dirac (belief θH) +
        ENNReal.ofReal (1 - γ) • Measure.dirac (belief θL) ∧
      (model F).value (model F).fullyInformative (belief θL) <
        (model F).value (model F).fullyInformative (belief θH) ∧
      indifferent < θH
    IsCongruent := fun θH θL => indifferent < θH ∧ θH < θL
    IsNoncongruent := fun θH θL => θL < indifferent ∧ indifferent < θH
    ReceivesNoInformation := fun F M c θ =>
      c ∈ (model F).choiceRules M ∧ noInformation F M c θ
    ReceivesCompleteInformation := fun F M c θ =>
      c ∈ (model F).choiceRules M ∧ completeInformation F M c θ
    ReceivesPartialInformation := fun F M c θ =>
      c ∈ (model F).choiceRules M ∧ ¬ noInformation F M c θ ∧ ¬ completeInformation F M c θ
    HasDensity := fun F f =>
      Measurable f ∧ (F : Measure (Belief 2)) = (volume.withDensity f).map belief
    IsConcentrated := fun π₁ π₂ => π₁ = 1 ∨ π₂ = 1
    concentratedExperiment := concentrated
    concentratedMenus := {q | Measurable q ∧ ∀ θ, q θ ∈ Set.Icc (-u₂) u₁}
    concentratedMenuExperiment := fun q θ => concentrated (q θ) }

/-- **The indifferent type.** Let $u_1, u_2 > 0$. In the binary environment of selling
information, the indifferent type $\theta^* = u_2 / (u_1 + u_2)$ lies in $[0, 1]$, and a type
$\theta \in [0, 1]$ has the same expected payoff $\sum_i \theta_i u_{ij}$ from the actions $a_1$
and $a_2$ under its belief, that is $\theta u_1 = (1 - \theta) u_2$, if and only if
$\theta = \theta^*$.

Source: [D. Bergemann, A. Bonatti and A. Smolin, *The design and price of information*, American
Economic Review 108(1) (2018), read in the journal's typeset PDF posted by the first author
(Section III, the indifferent type (13), p. 14)][bergemann2018design]. -/
theorem_wanted indifferentType_spec (u₁ u₂ : ℝ) (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) :
    let e := ❰sellingInformationWithBinaryStatesAndActions❱ u₁ u₂ hu₁ hu₂
    e.indifferentType ∈ unitInterval ∧
      ∀ θ : unitInterval,
        ∑ i, (e.typeBelief θ).weights i * e.payoff i 0 =
            ∑ i, (e.typeBelief θ).weights i * e.payoff i 1 ↔
          (θ : ℝ) = e.indifferentType

/-- **Value of a binary experiment.** Let $u_1, u_2 > 0$, let $F$ be a type distribution, let
$\pi_1, \pi_2 \in [0, 1]$ with $\pi_1 + \pi_2 \ge 1$, let $E = E(\pi_1, \pi_2)$ be the binary
experiment given by $\pi_1$ and $\pi_2$, let $\theta \in [0, 1]$ be a type, and write
$m = \max \{\theta u_1, (1 - \theta) u_2\}$. In the binary environment of selling information,
the value of $E$ to $\theta$ is

$$V(E, \theta) = \max \{\theta \pi_1 u_1 + (1 - \theta) \pi_2 u_2 - m, 0\}.$$

Moreover, following the signals (action $a_k$ after signal $s_k$) has expected payoff
$\sum_k \sum_i \theta_i \pi_{ik} u_{ik} = \theta \pi_1 u_1 + (1 - \theta) \pi_2 u_2$, reversing
them (action $a_2$ after $s_1$, $a_1$ after $s_2$) has expected payoff
$\theta u_1 (1 - \pi_1) + (1 - \theta) u_2 (1 - \pi_2)$, and
$\theta u_1 (1 - \pi_1) + (1 - \theta) u_2 (1 - \pi_2) \le (2 - \pi_1 - \pi_2) m \le m$.

Source: [D. Bergemann, A. Bonatti and A. Smolin, *The design and price of information*, American
Economic Review 108(1) (2018), read in the journal's typeset PDF posted by the first author
(Section III.A, binary experiments (14) and their value (15), p. 15)][bergemann2018design].
The source does not state the payoffs of following and reversing the signals or the bound on
reversing them. -/
theorem_wanted value_binaryExperiment (u₁ u₂ : ℝ) (hu₁ : 0 < u₁) (hu₂ : 0 < u₂)
    (F : ProbabilityMeasure (Belief 2)) (π₁ π₂ θ : unitInterval) :
    let e := ❰sellingInformationWithBinaryStatesAndActions❱ u₁ u₂ hu₁ hu₂
    let E := e.binaryExperiment π₁ π₂
    let w := e.typeBelief θ
    let m := max ((θ : ℝ) * u₁) ((1 - θ) * u₂)
    e.IsBinary π₁ π₂ →
      (e.model F).value E w = max ((θ : ℝ) * π₁ * u₁ + (1 - θ) * π₂ * u₂ - m) 0 ∧
      ∑ k : Fin 2, ∑ i, w.weights i * (E.signal i).weights k * e.payoff i k =
        (θ : ℝ) * π₁ * u₁ + (1 - θ) * π₂ * u₂ ∧
      ∑ k : Fin 2, ∑ i, w.weights i * (E.signal i).weights k * e.payoff i k.rev =
        (θ : ℝ) * u₁ * (1 - π₁) + (1 - θ) * u₂ * (1 - π₂) ∧
      (θ : ℝ) * u₁ * (1 - π₁) + (1 - θ) * u₂ * (1 - π₂) ≤ (2 - π₁ - π₂) * m ∧
      (2 - π₁ - π₂) * m ≤ m

/-- **Concentrated experiments and their value.** Let $u_1, u_2 > 0$ and let $F$ be a type
distribution. In the binary environment of selling information:
* a concentrated binary experiment, given by $\pi_1, \pi_2 \in [0, 1]$ with $\pi_1 = 1$ or
  $\pi_2 = 1$, has $q = \pi_1 u_1 - \pi_2 u_2 \in [-u_2, u_1]$ and is the concentrated
  experiment $E(q)$, so $q$ determines it;
* every $q \in [-u_2, u_1]$ is $\pi_1 u_1 - \pi_2 u_2$ for a concentrated binary experiment
  given by $\pi_1$ and $\pi_2$, which is $E(q)$;
* the experiments $E(-u_2)$ and $E(u_1)$ are uninformative (their signal distribution is the
  same in both states), and $E(u_1 - u_2)$ is the fully informative experiment $\bar E$;
* for $q \in [-u_2, u_1]$ and a type $\theta \in [0, 1]$, the value of $E(q)$ to $\theta$ is

    $$V(q, \theta) = \max \{\theta q + u_2 + \min \{u_1 - u_2 - q, 0\}
      - \max \{\theta u_1, (1 - \theta) u_2\}, 0\}.$$

Source: [D. Bergemann, A. Bonatti and A. Smolin, *The design and price of information*, American
Economic Review 108(1) (2018), read in the journal's typeset PDF posted by the first author
(Section III.C, the parametrization by $q$ and (21), p. 21)][bergemann2018design]. -/
theorem_wanted concentratedExperiment_spec (u₁ u₂ : ℝ) (hu₁ : 0 < u₁) (hu₂ : 0 < u₂)
    (F : ProbabilityMeasure (Belief 2)) :
    let e := ❰sellingInformationWithBinaryStatesAndActions❱ u₁ u₂ hu₁ hu₂
    (∀ π₁ π₂ : unitInterval, e.IsConcentrated π₁ π₂ →
      (π₁ : ℝ) * u₁ - π₂ * u₂ ∈ Set.Icc (-u₂) u₁ ∧
        e.concentratedExperiment (π₁ * u₁ - π₂ * u₂) = e.binaryExperiment π₁ π₂) ∧
    (∀ q ∈ Set.Icc (-u₂) u₁, ∃ π₁ π₂ : unitInterval, e.IsConcentrated π₁ π₂ ∧
      (π₁ : ℝ) * u₁ - π₂ * u₂ = q ∧ e.concentratedExperiment q = e.binaryExperiment π₁ π₂) ∧
    (e.concentratedExperiment (-u₂)).signal 0 = (e.concentratedExperiment (-u₂)).signal 1 ∧
    (e.concentratedExperiment u₁).signal 0 = (e.concentratedExperiment u₁).signal 1 ∧
    e.concentratedExperiment (u₁ - u₂) = (e.model F).fullyInformative ∧
    ∀ q ∈ Set.Icc (-u₂) u₁, ∀ θ : unitInterval,
      (e.model F).value (e.concentratedExperiment q) (e.typeBelief θ) =
        max ((θ : ℝ) * q + u₂ + min (u₁ - u₂ - q) 0 - max ((θ : ℝ) * u₁) ((1 - θ) * u₂)) 0

end

end WantedExt.Economics.SellingInformationBinary
