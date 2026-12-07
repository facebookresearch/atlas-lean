/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.LiminfLimsup

/-! # Partner strategies in linked multichannel donation games -/

@[expose] public section

namespace WantedExt.Biology.PartnerStrategiesWanted

open Filter Topology
open scoped BigOperators

noncomputable section

/-- Cooperation probabilities and implementation-error probabilities. -/
abbrev Probability := Set.Icc (0 : ℝ) 1

/-- `true` denotes cooperation and `false` denotes defection. -/
abbrev Profile (m : ℕ) := Fin m → Bool

/-- The first component is the observing player's action profile. -/
abbrev Outcome (m : ℕ) := Profile m × Profile m

/-- Chronologically ordered, publicly observed outcomes before round `t`. -/
abbrev History (m t : ℕ) := Fin t → Outcome m

/-- An unrestricted behavioral policy; the joint action law may correlate channels.
Any private randomized memory is represented by its conditional law given public history. -/
abbrev Strategy (m : ℕ) := (t : ℕ) → History m t → PMF (Profile m)

/-- Linked reactive cooperation probabilities indexed by the opponent's entire last profile. -/
abbrev LinkedStrategy (m : ℕ) := Profile m → Fin m → Probability

/-- Unlinked reactive cooperation probabilities indexed by the same channel's last action. -/
abbrev UnlinkedStrategy (m : ℕ) := Fin m → Bool → Probability

/-- The coordinatewise embedding of unlinked strategies into linked strategies. -/
def embed {m : ℕ} (p : UnlinkedStrategy m) : LinkedStrategy m :=
  fun a k => p k (a k)

/-- Independent cooperation choices with the prescribed coordinate probabilities. -/
def profileDistribution : (m : ℕ) → (Fin m → Probability) → PMF (Profile m)
  | 0, _ => PMF.pure Fin.elim0
  | n + 1, p =>
      (PMF.ofFintype (fun a : Bool =>
        if a then ENNReal.ofReal (p 0).val else ENNReal.ofReal (1 - (p 0).val)) (by
          rw [Fintype.sum_bool]
          simp only [Bool.false_eq_true, ite_false, ite_true]
          rw [← ENNReal.ofReal_add (p 0).property.1 (sub_nonneg.mpr (p 0).property.2)]
          simp)).bind fun a =>
        (profileDistribution n (fun k => p k.succ)).map (Fin.cons a)

/-- Reactive play begins after a fictitious all-cooperate opponent profile.
Positive independent errors make the long-run self-play rates independent of this choice. -/
def reactive {m : ℕ} (p : LinkedStrategy m) : Strategy m
  | 0, _ => profileDistribution m (p (fun _ => true))
  | n + 1, h => profileDistribution m (p (h (Fin.last n)).2)

/-- Each intended action is independently flipped with probability `ε`. -/
def implemented {m : ℕ} (ε : Probability) (d : PMF (Profile m)) : PMF (Profile m) :=
  d.bind fun a =>
    (profileDistribution m (fun _ => ε)).map fun flips k => Bool.xor (a k) (flips k)

/-- The same public history from the other player's perspective. -/
def swapHistory {m t : ℕ} (h : History m t) : History m t :=
  fun i => ((h i).2, (h i).1)

/-- Finite-history laws for simultaneous play, with independent randomness between players. -/
def historyDistribution {m : ℕ} (p q : Strategy m) (ε : Probability) :
    (t : ℕ) → PMF (History m t)
  | 0 => PMF.pure Fin.elim0
  | t + 1 =>
      (historyDistribution p q ε t).bind fun h =>
        (implemented ε (p t h)).bind fun a =>
          (implemented ε (q t (swapHistory h))).map fun b => Fin.snoc h (a, b)

/-- Expected average of an outcome observable during the first `N` rounds. -/
def average {m : ℕ} (p q : Strategy m) (ε : Probability)
    (f : Outcome m → ℝ) (N : ℕ) : ℝ :=
  (∑ t ∈ Finset.range N, ∑ h : History m (t + 1),
    (historyDistribution p q ε (t + 1) h).toReal * f (h (Fin.last t))) / (N : ℝ)

/-- The cooperation indicator in a channel. -/
def cooperation {m : ℕ} (a : Profile m) (k : Fin m) : ℝ :=
  if a k then 1 else 0

/-- Donation payoff to the first player: `b-c`, `-c`, `b`, `0` on `CC`, `CD`, `DC`, `DD`. -/
def stagePayoff {m : ℕ} (b c : Fin m → ℝ) (r : Outcome m) : ℝ :=
  ∑ k, (b k * cooperation r.2 k - c k * cooperation r.1 k)

/-- Upper long-run expected total average payoff. When all channel averages converge,
this equals the sum of their limits; the upper limit also handles nonconvergent opponents. -/
def payoff {m : ℕ} (b c : Fin m → ℝ) (p q : Strategy m) (ε : Probability) : ℝ :=
  limsup (average p q ε (stagePayoff b c)) atTop

/-- Implementation errors approach zero through strictly positive probabilities. -/
def positiveErrors : Filter Probability :=
  Filter.comap Subtype.val (𝓝[>] (0 : ℝ))

/-- Long-run self-play cooperation in one channel. -/
def cooperationRate {m : ℕ} (p : LinkedStrategy m) (ε : Probability) (k : Fin m) : ℝ :=
  limsup (average (reactive p) (reactive p) ε (fun r => cooperation r.1 k)) atTop

/-- Self-play has limiting average cooperation rates for positive errors, and each rate
tends to one as the error probability tends to zero from above. -/
def SelfCooperative {m : ℕ} (p : LinkedStrategy m) : Prop :=
  ∀ k,
    (∀ ε : Probability, 0 < ε.val → ε.val < 1 →
      Tendsto (average (reactive p) (reactive p) ε (fun r => cooperation r.1 k))
        atTop (𝓝 (cooperationRate p ε k))) ∧
    Tendsto (fun ε => cooperationRate p ε k) positiveErrors (𝓝 1)

/-- Every full-history opponent's upper average payoff advantage is asymptotically
nonpositive. No convergence or finite-memory assumption is imposed on opponents. -/
def Nash {m : ℕ} (b c : Fin m → ℝ) (p : LinkedStrategy m) : Prop :=
  ∀ q : Strategy m, ∀ δ : ℝ, 0 < δ →
    ∀ᶠ ε in positiveErrors,
      payoff b c q (reactive p) ε ≤ payoff b c (reactive p) (reactive p) ε + δ

/-- A partner is a Nash equilibrium that is self-cooperative in every channel. -/
def Partner {m : ℕ} (b c : Fin m → ℝ) (p : LinkedStrategy m) : Prop :=
  Nash b c p ∧ SelfCooperative p

/-- Benefit-weighted deterrence after each opponent profile. -/
def LinkedBounds {m : ℕ} (b c : Fin m → ℝ) (p : LinkedStrategy m) : Prop :=
  ∀ a, (∑ k, c k * (1 - cooperation a k)) ≤ ∑ k, b k * (1 - (p a k).val)

/-- Cooperation after defection is bounded separately in each unlinked channel. -/
def UnlinkedBounds {m : ℕ} (b c : Fin m → ℝ) (p : UnlinkedStrategy m) : Prop :=
  ∀ k, (p k false).val ≤ 1 - c k / b k

/-- Only channel `i` defects; with two channels this is `DC` or `CD`. -/
def singleDefection {m : ℕ} (i : Fin m) : Profile m :=
  fun k => decide (k ≠ i)

/-- The three weighted bounds for two distinct channels, ordered as `i`, `j`. -/
def TwoChannelBounds {m : ℕ} (b c : Fin m → ℝ) (p : LinkedStrategy m)
    (i j : Fin m) : Prop :=
  (b i * (p (singleDefection i) i).val + b j * (p (singleDefection i) j).val) /
      (b i + b j) ≤ 1 - c i / (b i + b j) ∧
  (b i * (p (singleDefection j) i).val + b j * (p (singleDefection j) j).val) /
      (b i + b j) ≤ 1 - c j / (b i + b j) ∧
  (b i * (p (fun _ => false) i).val + b j * (p (fun _ => false) j).val) /
      (b i + b j) ≤ 1 - (c i + c j) / (b i + b j)

/-- Partner characterization in a finite nonempty collection of donation games with
`0 < c k < b k`. For self-cooperative reactive strategies, the linked benefit-weighted
bounds and the unlinked coordinate thresholds are exactly the partner conditions.
In two channels, self-cooperation forces both responses to `CC` to be one, and partnership
is equivalent to the three weighted bounds after `DC`, `CD`, and `DD`.
For at least two channels, unlinked strategies and unlinked partners are proper subclasses
of linked strategies and linked partners. A linked partner can exceed one channel's
unlinked forgiveness threshold by compensating in another defected channel.

Payoffs use limiting expected averages, extended to arbitrary history-dependent opponents
by the upper limit of the total average. Cooperation choices of reactive players and
implementation flips are independent across channels; arbitrary opponents need not make
independent choices. Self-cooperation uses positive errors tending to zero, with the
long-run limit taken first. Finiteness and nonemptiness are explicit in `m` and `hm`.

Source: K. Donahue, O. P. Hauser, M. A. Nowak, and C. Hilbe, "Evolving cooperation in
multichannel games", Nature Communications 11 (2020), 3885,
https://doi.org/10.1038/s41467-020-17730-3. Results, Equations (4)–(5); Methods,
"Multichannel games", Equations (6)–(7) and implementation errors, and "Analytical results
for reactive strategies"; Supplementary Note 2, Equations (6)–(9) and effective strategies
under errors; Supplementary Note 3, Definition, Propositions 1–4 and Equation (28);
Supplementary Note 5, Akin's Lemma, Equations (49)–(50), and the proof of Proposition 1,
Equations (60)–(66). -/
public theorem_wanted partner_iff_reactive_bounds (m : ℕ) (hm : 0 < m)
    (b c : Fin m → ℝ) (hc : ∀ k, 0 < c k) (hcb : ∀ k, c k < b k) :
    (∀ p : LinkedStrategy m, SelfCooperative p → (Partner b c p ↔ LinkedBounds b c p)) ∧
    (∀ p : UnlinkedStrategy m, SelfCooperative (embed p) →
      (Partner b c (embed p) ↔ UnlinkedBounds b c p)) ∧
    (m = 2 → ∀ i j : Fin m, i ≠ j → ∀ p : LinkedStrategy m, SelfCooperative p →
      (∀ k, (p (fun _ => true) k).val = 1) ∧
      (Partner b c p ↔ TwoChannelBounds b c p i j)) ∧
    (2 ≤ m →
      (Set.range (embed (m := m)) ⊂ (Set.univ : Set (LinkedStrategy m))) ∧
      ({p | p ∈ Set.range (embed (m := m)) ∧ Partner b c p} ⊂ {p | Partner b c p}) ∧
      ∃ (p : LinkedStrategy m) (a : Profile m) (i j : Fin m),
        Partner b c p ∧ p ∉ Set.range (embed (m := m)) ∧ i ≠ j ∧
        a i = false ∧ a j = false ∧
        1 - c i / b i < (p a i).val ∧ (p a j).val < 1 - c j / b j)

end

end WantedExt.Biology.PartnerStrategiesWanted
