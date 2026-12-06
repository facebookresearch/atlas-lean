/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Order.Real

/-!
# Evolutionary stability of honest and hypocritical action rules

Indirect reciprocity with public and private interactions. Donors follow one of
16 action rules; reputations are assigned by one of 256 second-order social
norms. A rule is an evolutionarily stable strategy (ESS) when, in a population
playing it, it is the unique best response among all rules, with payoffs taken
at the reputation equilibrium of the reduced model (vanishing assessment
errors).
-/

@[expose] public section

namespace WantedExt.Biology.HonestHypocriticalStabilityWanted

open Topology

/-- The donor's move: cooperate or defect. -/
inductive Act : Type where
  | C : Act
  | D : Act
  deriving DecidableEq

instance : Fintype Act := ⟨{.C, .D}, by intro x; cases x <;> simp⟩

/-- Binary reputation: good or bad. -/
inductive Rep : Type where
  | good : Rep
  | bad : Rep
  deriving DecidableEq

instance : Fintype Rep := ⟨{.good, .bad}, by intro x; cases x <;> simp⟩

/-- Interaction setting: public or private. -/
inductive Setting : Type where
  | pub : Setting
  | priv : Setting
  deriving DecidableEq

instance : Fintype Setting := ⟨{.pub, .priv}, by intro x; cases x <;> simp⟩

/-- An action rule: the donor's move against a good or bad recipient in each
setting. There are 16 rules. -/
abbrev Rule := Setting → Rep → Act

/-- A second-order social norm: the donor's new reputation from the setting, the
donor's action and the recipient's reputation. There are 256 norms. -/
abbrev Norm := Setting → Act → Rep → Rep

/-- Unconditional defection `DDDD`. -/
def DDDD : Rule := fun _ _ => .D

/-- The hypocritical rule `CDDD`: cooperate with good recipients only in public. -/
def CDDD : Rule := fun s r =>
  match s, r with
  | .pub, .good => .C
  | _, _ => .D

/-- The honest rule `CDCD`: cooperate with good recipients and defect against bad
ones, in both settings. -/
def CDCD : Rule := fun _ r =>
  match r with
  | .good => .C
  | .bad => .D

/-- `CCCD`: cooperate except against bad recipients in private. -/
def CCCD : Rule := fun s r =>
  match s, r with
  | .priv, .bad => .D
  | _, _ => .C

/-- `CDCC`: defect only against bad recipients in public. -/
def CDCC : Rule := fun s r =>
  match s, r with
  | .pub, .bad => .D
  | _, _ => .C

/-- Probability that an interaction takes place in a setting: public with
probability `p`, private with probability `1 - p`. -/
def settingProb : Setting → ℝ → ℝ
  | .pub, p => p
  | .priv, p => 1 - p

/-- Observation probability in a setting: public interactions are always
observed, private ones with probability `q`. -/
def obsProb : Setting → ℝ → ℝ
  | .pub, _ => 1
  | .priv, q => q

/-- Overall observation probability `q̄ = p + (1 - p) * q`. -/
def qbar (p q : ℝ) : ℝ := p + (1 - p) * q

/-- Indicator that an action is cooperation. -/
def indCoop : Act → ℝ
  | .C => 1
  | .D => 0

/-- Indicator that a reputation is good. -/
def indGood : Rep → ℝ
  | .good => 1
  | .bad => 0

/-- Probability that an observed donor action is assessed good: the norm's
verdict, flipped with the assessment error probability `e`. -/
def assessGood (N : Norm) (s : Setting) (a : Act) (r : Rep) (e : ℝ) : ℝ :=
  (1 - e) * indGood (N s a r) + e * (1 - indGood (N s a r))

/-- Expected probability, over recipient reputations (good with probability
`g`), that a donor playing rule `R` in setting `s` is assessed good. -/
def expAssessGood (N : Norm) (R : Rule) (s : Setting) (e g : ℝ) : ℝ :=
  g * assessGood N s (R s .good) .good e +
    (1 - g) * assessGood N s (R s .bad) .bad e

/-- Per-interaction probability that a bad player's reputation turns good.
Only the donor's reputation updates, and each player is the donor with
probability `1 / 2`. -/
noncomputable def transBadToGood (N : Norm) (R : Rule) (p q e1 e2 g : ℝ) : ℝ :=
  (1 / 2) *
    (settingProb .pub p * obsProb .pub q * expAssessGood N R .pub e1 g +
      settingProb .priv p * obsProb .priv q * expAssessGood N R .priv e2 g)

/-- Per-interaction probability that a good player's reputation turns bad. -/
noncomputable def transGoodToBad (N : Norm) (R : Rule) (p q e1 e2 g : ℝ) : ℝ :=
  (1 / 2) *
    (settingProb .pub p * obsProb .pub q * (1 - expAssessGood N R .pub e1 g) +
      settingProb .priv p * obsProb .priv q * (1 - expAssessGood N R .priv e2 g))

/-- Resident equilibrium fraction of good players: the reputation fixed point
`g = PbadToGood / (PbadToGood + PgoodToBad)`. The transition probabilities are
affine in `g`, so this is the root in `(0, 1)` of an explicit quadratic
equation (linear when the quadratic coefficient vanishes). The continuation
probability cancels from the fixed-point equation. -/
noncomputable def gStar (N : Norm) (R : Rule) (p q e1 e2 : ℝ) : ℝ :=
  let Pbg : ℝ → ℝ := fun g => transBadToGood N R p q e1 e2 g
  let Pgb : ℝ → ℝ := fun g => transGoodToBad N R p q e1 e2 g
  let a1 := Pbg 1 - Pbg 0
  let b1 := Pbg 0
  let a2 := Pgb 1 - Pgb 0
  let b2 := Pgb 0
  let A := a1 + a2
  let B := b1 + b2 - a1
  if A = 0 then b1 / (a2 + b2 + b1)
  else
    let D := B ^ 2 - 4 * A * (-b1)
    let r := (-B + Real.sqrt D) / (2 * A)
    if 0 < r ∧ r < 1 then r else (-B - Real.sqrt D) / (2 * A)

/-- Long-run fraction of time a mutant playing `M` in a resident-`R` population
spends with a good reputation: the stationary distribution of its two-state
reputation chain at the resident equilibrium. -/
noncomputable def mutStatGood (N : Norm) (M R : Rule) (p q e1 e2 : ℝ) : ℝ :=
  let g := gStar N R p q e1 e2
  let Qbg := transBadToGood N M p q e1 e2 g
  let Qgb := transGoodToBad N M p q e1 e2 g
  Qbg / (Qbg + Qgb)

/-- Expected per-interaction payoff rate of a mutant rule `M` in a resident-`R`
population: donor cooperation costs `c`, and residents' cooperation confers
benefit `b` on the recipient. Lifetime payoffs scale these rates uniformly, so
best-response comparisons reduce to rates. -/
noncomputable def payoffRate (N : Norm) (M R : Rule) (b c p q e1 e2 : ℝ) : ℝ :=
  let g := gStar N R p q e1 e2
  let mu := mutStatGood N M R p q e1 e2
  let donorCoop :=
    g * (p * indCoop (M .pub .good) + (1 - p) * indCoop (M .priv .good)) +
      (1 - g) * (p * indCoop (M .pub .bad) + (1 - p) * indCoop (M .priv .bad))
  let recipHelp :=
    mu * (p * indCoop (R .pub .good) + (1 - p) * indCoop (R .priv .good)) +
      (1 - mu) * (p * indCoop (R .pub .bad) + (1 - p) * indCoop (R .priv .bad))
  (1 / 2) * (-c) * donorCoop + (1 / 2) * b * recipHelp

/-- A rule is an evolutionarily stable strategy under a norm when, in the
reduced model — negligibly small but positive assessment error rates — it is
the unique best response among all rules, with payoffs taken at the reputation
equilibrium. -/
noncomputable def IsESS (N : Norm) (R : Rule) (b c p q : ℝ) : Prop :=
  ∀ M : Rule,
    M ≠ R →
      ∀ᶠ e : ℝ × ℝ in 𝓝 (0, 0),
        (0 < e.1 ∧ e.1 < 1 ∧ 0 < e.2 ∧ e.2 < 1) →
          payoffRate N M R b c p q e.1 e.2 < payoffRate N R R b c p q e.1 e.2

/-- Simple Standing in one situation: cooperation with good is good, defection
against good is bad, and both cooperation and defection against bad are good. -/
def IsSimpleStanding (N : Norm) (s : Setting) : Prop :=
  N s .C .good = .good ∧
    N s .D .good = .bad ∧ N s .C .bad = .good ∧ N s .D .bad = .good

/-- Stern Judging in one situation: as Simple Standing, except cooperation
against bad is bad. -/
def IsSternJudging (N : Norm) (s : Setting) : Prop :=
  N s .C .good = .good ∧
    N s .D .good = .bad ∧ N s .C .bad = .bad ∧ N s .D .bad = .good

/-- Shunning in one situation: as Simple Standing, except both cooperation and
defection against bad are bad. -/
def IsShunning (N : Norm) (s : Setting) : Prop :=
  N s .C .good = .good ∧
    N s .D .good = .bad ∧ N s .C .bad = .bad ∧ N s .D .bad = .bad

/-- Decidability of the qualifying-norm predicate, for counting the norms. -/
noncomputable instance : DecidablePred fun (N : Norm) =>
    ∀ s : Setting, IsSimpleStanding N s ∨ IsSternJudging N s ∨ IsShunning N s :=
  fun _ => Classical.propDecidable _

/-- **Evolutionary stability of honest and hypocritical action rules.** Across
all 256 norms: unconditional defection `DDDD` is an ESS under every norm; it is
the only ESS when `b / c` is below both `q̄ / q` and `q̄ / p`; above `q̄ / p`
the hypocritical rule `CDDD` is an ESS under suitable norms; the honest rule
`CDCD` is an ESS exactly when `b / c > q̄ / q` and each situation is assessed
by Simple Standing, Stern Judging or Shunning (9 such norms); above
`q̄ / ((1 - p) * q)` the rule `CCCD`, and above `q̄ / (p * q)` the rule `CDCC`,
are ESS under suitable norms. Moreover `q̄ / q = 1 + p * (1 - q) / q < 1 / q`.

Donor cooperation costs `c` and confers benefit `b`; interactions are public
with probability `p` (always observed) and private otherwise (observed with
probability `q`). The reduced model (vanishing error rates, long-lived players)
is formalized by strict best-response comparisons holding eventually for small
positive error rates, with lifetime payoffs reduced to per-interaction rates;
each player is the donor with probability `1 / 2`.

Source: H. Ohtsuki, Y. Iwasa and M. A. Nowak, "Reputation effects in public and
private interactions", PLoS Computational Biology 11 (2015), e1004527,
Introduction, Models and Results, and S1 Text, Sections 1.1, 2.3, 3.4 and 4.1,
https://doi.org/10.1371/journal.pcbi.1004527. -/
public theorem_wanted honest_hypocritical_stability (b c p q : ℝ) (hc : 0 < c)
    (hbc : c < b) (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1) :
    let qb := qbar p q
    (∀ N : Norm, IsESS N DDDD b c p q) ∧
      ((b / c < qb / q ∧ b / c < qb / p) →
        ∀ N : Norm, ∀ R : Rule, IsESS N R b c p q → R = DDDD) ∧
      ((qb / p < b / c) → ∃ N : Norm, IsESS N CDDD b c p q) ∧
      (∀ N : Norm,
        IsESS N CDCD b c p q ↔
          (qb / q < b / c ∧
            ∀ s : Setting,
              IsSimpleStanding N s ∨ IsSternJudging N s ∨ IsShunning N s)) ∧
      (Fintype.card
            {N : Norm //
              ∀ s : Setting,
                IsSimpleStanding N s ∨ IsSternJudging N s ∨ IsShunning N s} =
          9) ∧
      ((qb / ((1 - p) * q) < b / c) → ∃ N : Norm, IsESS N CCCD b c p q) ∧
      ((qb / (p * q) < b / c) → ∃ N : Norm, IsESS N CDCC b c p q) ∧
      (qb / q = 1 + p * (1 - q) / q ∧ qb / q < 1 / q) ∧
      (Fintype.card Rule = 16 ∧ Fintype.card Norm = 256)

end WantedExt.Biology.HonestHypocriticalStabilityWanted
