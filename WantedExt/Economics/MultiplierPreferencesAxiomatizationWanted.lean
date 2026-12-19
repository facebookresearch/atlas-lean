/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.ExpectedUtility.VonNeumannMorgenstern
public import Domains.Economics.Preference.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Module
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Function.SimpleFunc
public import Mathlib.MeasureTheory.Measure.AddContent
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Axiomatization of multiplier preferences -/

@[expose] public section

open MeasureTheory MathlibExt.Economics
open scoped ENNReal

namespace WantedExt.Economics.MultiplierPreferencesAxiomatization

abbrev Lottery (Z : Type*) := Convexity.StdSimplex ℝ Z

abbrev Act (S Z : Type*) [MeasurableSpace S] := SimpleFunc S (Lottery Z)

noncomputable def mixActs {S Z : Type*} [MeasurableSpace S]
    (α : Set.Icc (0 : ℝ) 1) (f g : Act S Z) : Act S Z :=
  f.bind fun π => g.map (ExpectedUtility.mix α.val α.property.1 α.property.2 π)

abbrev constantAct {S Z : Type*} [MeasurableSpace S] (π : Lottery Z) : Act S Z :=
  SimpleFunc.const S π

noncomputable def onEvent {S Z : Type*} [MeasurableSpace S]
    (E : Set S) (hE : MeasurableSet E) (f h : Act S Z) : Act S Z :=
  f.piecewise E hE h

def Nonnull {S Z : Type*} [MeasurableSpace S]
    (R : Act S Z → Act S Z → Prop) (E : Set S) (hE : MeasurableSet E) : Prop :=
  ∃ f g h, PreferenceRelation.StrictPref R (onEvent E hE f h) (onEvent E hE g h)

abbrev FinitelyAdditiveProbability (S : Type*) [MeasurableSpace S] :=
  {p : AddContent ℝ {E : Set S | MeasurableSet E} //
    (∀ E, MeasurableSet E → 0 ≤ p E) ∧ p Set.univ = 1 ∧
      ∀ E, ¬ MeasurableSet E → p E = 0}

def MatchesProbability {S : Type*} [MeasurableSpace S]
    (p : FinitelyAdditiveProbability S) (μ : ProbabilityMeasure S) : Prop :=
  ∀ E, MeasurableSet E → p.val E = (μ E).toReal

noncomputable def relativeEntropy {S : Type*} [MeasurableSpace S]
    (p : FinitelyAdditiveProbability S) (q : ProbabilityMeasure S) : ℝ≥0∞ := by
  classical
  exact if h : ∃ μ : ProbabilityMeasure S, MatchesProbability p μ then
    InformationTheory.klDiv (h.choose : Measure S) (q : Measure S)
  else ⊤

noncomputable def simpleIntegral {S : Type*} [MeasurableSpace S]
    (p : FinitelyAdditiveProbability S) (v : SimpleFunc S ℝ) : ℝ :=
  ∑ r ∈ v.range, r * p.val (v ⁻¹' {r})

noncomputable def multiplierObjective {S Z : Type*} [MeasurableSpace S]
    (θ : ℝ≥0∞) (u : Lottery Z → ℝ) (q : ProbabilityMeasure S)
    (f : Act S Z) (p : FinitelyAdditiveProbability S) : EReal :=
  (simpleIntegral p (f.map u) : EReal) + (θ * relativeEntropy p q : ℝ≥0∞)

def ValidParameters {Z : Type*} (θ : ℝ≥0∞) (u : Lottery Z → ℝ) : Prop :=
  0 < θ ∧ Convexity.IsAffineMap ℝ u ∧ ∃ π π', u π ≠ u π'

def IsMultiplierRepresentation {S Z : Type*} [MeasurableSpace S]
    (R : Act S Z → Act S Z → Prop) (θ : ℝ≥0∞) (u : Lottery Z → ℝ)
    (q : ProbabilityMeasure S) : Prop :=
  ValidParameters θ u ∧ ∃ V : Act S Z → ℝ,
    (∀ f, ∃ p : FinitelyAdditiveProbability S,
      multiplierObjective θ u q f p = (V f : EReal) ∧
      ∀ p' : FinitelyAdditiveProbability S, (V f : EReal) ≤
        multiplierObjective θ u q f p') ∧
    ∀ f g, R f g ↔ V g ≤ V f

def A1 {S Z : Type*} [MeasurableSpace S]
    (R : Act S Z → Act S Z → Prop) : Prop :=
  (∀ f g, R f g ∨ R g f) ∧ ∀ f g h, R f g → R g h → R f h

def A2 {S Z : Type*} [MeasurableSpace S]
    (R : Act S Z → Act S Z → Prop) : Prop :=
  ∀ (f g : Act S Z) (π π' : Lottery Z) (α : Set.Icc (0 : ℝ) 1),
    0 < α.val → α.val < 1 →
    R (mixActs α f (constantAct π)) (mixActs α g (constantAct π)) →
    R (mixActs α f (constantAct π')) (mixActs α g (constantAct π'))

def A3 {S Z : Type*} [MeasurableSpace S]
    (R : Act S Z → Act S Z → Prop) : Prop :=
  ∀ f g h : Act S Z,
    IsClosed {β : ℝ | ∃ hβ : β ∈ Set.Icc (0 : ℝ) 1,
      R (mixActs ⟨β, hβ⟩ f g) h} ∧
    IsClosed {β : ℝ | ∃ hβ : β ∈ Set.Icc (0 : ℝ) 1,
      R h (mixActs ⟨β, hβ⟩ f g)}

def A4 {S Z : Type*} [MeasurableSpace S]
    (R : Act S Z → Act S Z → Prop) : Prop :=
  ∀ f g : Act S Z, (∀ s, R (constantAct (f s)) (constantAct (g s))) → R f g

def A5 {S Z : Type*} [MeasurableSpace S]
    (R : Act S Z → Act S Z → Prop) : Prop :=
  ∀ (f g : Act S Z) (α : Set.Icc (0 : ℝ) 1), 0 < α.val → α.val < 1 →
    R f g → R g f → R (mixActs α f g) f

def A6 {S Z : Type*} [MeasurableSpace S]
    (R : Act S Z → Act S Z → Prop) : Prop :=
  ∃ f g, PreferenceRelation.StrictPref R f g

def A8 {S Z : Type*} [MeasurableSpace S]
    (R : Act S Z → Act S Z → Prop) : Prop :=
  ∀ (E : ℕ → Set S) (hE : ∀ n, MeasurableSet (E n)),
    Antitone E → (⋂ n, E n) = ∅ →
    ∀ (f g : Act S Z) (π : Lottery Z), PreferenceRelation.StrictPref R f g →
      ∃ n, PreferenceRelation.StrictPref R
        (onEvent (E n) (hE n) (constantAct π) f) g

def P2 {S Z : Type*} [MeasurableSpace S]
    (R : Act S Z → Act S Z → Prop) : Prop :=
  ∀ (E : Set S) (hE : MeasurableSet E) (f g h h' : Act S Z),
    R (onEvent E hE f h) (onEvent E hE g h) →
    R (onEvent E hE f h') (onEvent E hE g h')

/-- **Axiomatization of multiplier preferences.** On an arbitrary measurable state
space `S`, lotteries are finitely supported probability distributions on an arbitrary
consequence set `Z`, and acts are finite-valued functions with measurable fibers.
Mixtures are statewise, lotteries are constant acts, and `onEvent E f h` equals `f`
on the measurable event `E` and `h` elsewhere. An event is nonnull when some such
patched acts are strictly ranked.

Finitely additive probabilities are nonnegative normalized additive contents on
measurable events, extended by zero off the sigma-algebra. Their integral of a real
simple function is the sum of each value times its fiber's probability. For a
countably additive reference probability `q`, relative entropy is the extended
Kullback–Leibler divergence of the matching countably additive probability,
and is infinite when none exists or absolute continuity fails; a nonintegrable
log-likelihood ratio also gives infinite entropy. The multiplier objective is
`∫ u(f(s)) dp + θ R(p ‖ q)`, with extended nonnegative `θ > 0` (including infinity)
and the convention `0 * ∞ = 0`. A representation requires nonconstant affine `u`,
a real-valued representing function, and attainment of its minimum over all
finitely additive probabilities for every act.

Given three pairwise disjoint measurable nonnull events, the preference satisfies
A1 (completeness and transitivity), A2 (weak certainty independence), A3 (both closed
mixture contours including endpoints), A4 (statewise monotonicity), A5 (uncertainty
aversion), A6 (nondegeneracy), A8 (weak monotone continuity for decreasing measurable
events with empty intersection), and P2 (the sure-thing principle) if and only if
it has a multiplier representation. Given one representing triple and another
valid triple, the latter represents the same preference if and only if their
reference probabilities agree and, for some `a > 0` and real `b`,
`u' = a * u'' + b` pointwise and `θ' = a * θ''`.

Source: T. Strzalecki, "Axiomatic foundations of multiplier preferences",
_Econometrica_ 79(1) (2011), 47–73, https://doi.org/10.3982/ECTA8155,
Section 2.1, Definitions 1–2, Sections 3.1–3.2, Definition 3 and Theorem 1. -/
theorem_wanted multiplierPreferences_axiomatization_and_identification
    (S Z : Type*) [MeasurableSpace S] (R : Act S Z → Act S Z → Prop)
    (E : Fin 3 → Set S) (hE : ∀ i, MeasurableSet (E i))
    (hdisjoint : Pairwise (fun i j => Disjoint (E i) (E j)))
    (hnonnull : ∀ i, Nonnull R (E i) (hE i)) :
    ((A1 R ∧ A2 R ∧ A3 R ∧ A4 R ∧ A5 R ∧ A6 R ∧ A8 R ∧ P2 R) ↔
      ∃ (θ : ℝ≥0∞) (u : Lottery Z → ℝ) (q : ProbabilityMeasure S),
        IsMultiplierRepresentation R θ u q) ∧
    (∀ (θ' θ'' : ℝ≥0∞) (u' u'' : Lottery Z → ℝ)
      (q' q'' : ProbabilityMeasure S),
      IsMultiplierRepresentation R θ' u' q' → ValidParameters θ'' u'' →
      (IsMultiplierRepresentation R θ'' u'' q'' ↔
        q' = q'' ∧ ∃ (a : ℝ) (b : ℝ), 0 < a ∧
          (∀ π, u' π = a * u'' π + b) ∧ θ' = ENNReal.ofReal a * θ''))

end WantedExt.Economics.MultiplierPreferencesAxiomatization
