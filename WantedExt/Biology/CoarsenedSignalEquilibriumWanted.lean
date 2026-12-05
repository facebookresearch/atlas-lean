/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import MathlibExt.GameTheory.BackwardInduction
public import MathlibExt.GameTheory.StrategicGame

/-!
# Coarsened signals make high-signal treatment a Markov perfect equilibrium

Two physicians share an antibiotic stock depleted by each treatment; coarsening the
diagnostic signal to high/low can make treating only high-signal patients an equilibrium.
-/

@[expose] public section

namespace WantedExt.Biology.CoarsenedSignalEquilibriumWanted

/-- Coarsened antibiotic-treatment game. Two physicians (`Fin 2`) each see one patient per
period; the E-state counts remaining antibiotic doses. The continuous diagnostic signal has
been coarsened to high/low at threshold `T`: `F T` is the probability of a low signal and
`pH` (`pL`) the induced posterior of a high (low) signal. Effectiveness per dose is `α`;
`r1` and `r2` are the utilities of a bacterial infection without and with effective
treatment. In the source `F`, `pH` and `pL` arise as the distribution function and the
conditional expectations `E[p | p ≥ T]` and `E[p | p < T]` of a strictly positive
continuous density on `[0,1]`; the wanted theorem below imposes the posterior bounds this
construction guarantees (`0 ≤ pL < T ≤ pH ≤ 1`) as hypotheses. The equilibrium condition
uses only these coarsened parameters. -/
structure DichotomousGame where
  α : ℝ
  r1 : ℝ
  r2 : ℝ
  F : ℝ → ℝ
  T : ℝ
  pH : ℝ
  pL : ℝ

/-- A stationary Markov decision rule for one E-state: treat every patient or only
high-signal patients. These are the only two rules available under the dichotomous
signal. -/
inductive TreatRule where
  | treatAll : TreatRule
  | highOnly : TreatRule

/-- Prior probability `P(B)` of bacterial infection: the mixture
`(1 - F T) * pH + F T * pL` of the induced posteriors. -/
def priorProb (G : DichotomousGame) : ℝ :=
  (1 - G.F G.T) * G.pH + G.F G.T * G.pL

/-- Probability that physician `i` treats his patient in E-state `k`: `1` under `treatAll`,
and `1 - F T` (the probability of a high signal) under `highOnly`. -/
def treatProb (G : DichotomousGame) (σ : Fin 2 → ℕ → TreatRule) (i : Fin 2) (k : ℕ) : ℝ :=
  match σ i k with
  | .treatAll => 1
  | .highOnly => 1 - G.F G.T

/-- Expected infection posterior of physician `i`'s patient conditional on treating in
E-state `k`: the prior `P(B)` under `treatAll` and the high-signal posterior under
`highOnly`. -/
def treatPost (G : DichotomousGame) (σ : Fin 2 → ℕ → TreatRule) (i : Fin 2) (k : ℕ) : ℝ :=
  match σ i k with
  | .treatAll => priorProb G
  | .highOnly => G.pH

/-- Physician `i`'s immediate expected payoff in E-state `k`: treatment probability times
treated posterior times effectiveness `k * α` times the utility gain `r2 - r1`, from
`u(p, k) = p * k * α * (r2 - r1)`; withholding yields `0`. -/
def immediate (G : DichotomousGame) (σ : Fin 2 → ℕ → TreatRule) (i : Fin 2) (k : ℕ) : ℝ :=
  treatProb G σ i k * treatPost G σ i k * (k : ℝ) * G.α * (G.r2 - G.r1)

/-- Probability both physicians treat in E-state `k` (independent signals), so the next
E-state is `k - 2`. -/
def probBoth (G : DichotomousGame) (σ : Fin 2 → ℕ → TreatRule) (k : ℕ) : ℝ :=
  treatProb G σ 0 k * treatProb G σ 1 k

/-- Probability exactly one physician treats in E-state `k`, so the next E-state is
`k - 1`. -/
def probOne (G : DichotomousGame) (σ : Fin 2 → ℕ → TreatRule) (k : ℕ) : ℝ :=
  treatProb G σ 0 k * (1 - treatProb G σ 1 k) +
    treatProb G σ 1 k * (1 - treatProb G σ 0 k)

/-- Probability neither physician treats in E-state `k`, so the E-state stays at `k`. -/
def probNone (G : DichotomousGame) (σ : Fin 2 → ℕ → TreatRule) (k : ℕ) : ℝ :=
  (1 - treatProb G σ 0 k) * (1 - treatProb G σ 1 k)

/-- One backward-induction step: physician `i`'s value in E-state `k` given his values
`vSub1` and `vSub2` in E-states `k - 1` and `k - 2`, solving the Bellman equation for the
self-loop in which neither physician treats. -/
noncomputable def bellmanStep (G : DichotomousGame) (σ : Fin 2 → ℕ → TreatRule)
    (i : Fin 2) (k : ℕ) (vSub1 vSub2 : ℝ) : ℝ :=
  (immediate G σ i k + probOne G σ k * vSub1 + probBoth G σ k * vSub2) /
    (1 - probNone G σ k)

/-- Physician `i`'s expected total payoff from E-state `k` under the stationary profile `σ`,
by backward induction from the terminal E-state `0` (value `0`, where the game ends). -/
noncomputable def totalValue (G : DichotomousGame) (σ : Fin 2 → ℕ → TreatRule)
    (i : Fin 2) : ℕ → ℝ
  | 0 => 0
  | 1 => bellmanStep G σ i 1 (totalValue G σ i 0) (totalValue G σ i 0)
  | (n + 2) => bellmanStep G σ i (n + 2) (totalValue G σ i (n + 1)) (totalValue G σ i n)

/-- The E-state-`k` continuation game: each physician chooses a stationary Markov rule and
is paid his expected total payoff from `k`. -/
noncomputable def continuationGame (G : DichotomousGame) (k : ℕ) :
    MathlibExt.GameTheory.StrategicGame (Fin 2) (fun _ => ℕ → TreatRule) where
  payoff := fun i σ => totalValue G σ i k
  strategy_nonempty := fun _ => ⟨fun _ => .highOnly⟩

/-- The symmetric high-signal profile: both physicians treat only high-signal patients in
every E-state. -/
def highOnlyProfile : Fin 2 → ℕ → TreatRule := fun _ _ => .highOnly

/-- Markov perfection: `σ` is a Nash equilibrium of every E-state continuation game, i.e.
no physician gains from any unilateral deviation to another stationary Markov rule from
any E-state `0, …, M`. This is subgame perfection across E-states, the stochastic-game
analogue of `MathlibExt.GameTheory.PerfectInfoGame.Profile.IsSubgamePerfect`; its
backward-induction analysis is the listed prerequisite
`MathlibExt.GameTheory.PerfectInfoGame.Profile.exists_isBackwardInduction_isSubgamePerfect`. -/
def IsMarkovPerfect (G : DichotomousGame) (M : ℕ) (σ : Fin 2 → ℕ → TreatRule) : Prop :=
  ∀ k : Fin (M + 1), (continuationGame G k.val).IsNash σ

/-- **Coarsened signals make high-signal treatment a Markov perfect equilibrium.** Under
the dichotomous signal, the symmetric profile in which both physicians treat only
high-signal patients in every E-state is a Markov perfect equilibrium if and only if the
gap between the two posteriors is at least the prior probability of infection,
`pH - pL ≥ P(B)`. The condition involves only the information structure (`pH`, `pL`,
`F T`), not the utilities, the effectiveness levels or the depletion rate. Hypotheses `hα`
(positive effectiveness per dose), `hq0`/`hq1` (interior coarsening threshold, from the
source's strictly positive continuous density) and `hM` (nontrivial initial E-state)
supply the source's standard conditions omitted from the terse page. Hypotheses `hpL`,
`hLT`, `hTH` and `hpH1` constrain `pH` and `pL` to genuine induced posteriors,
`0 ≤ pL < T ≤ pH ≤ 1`, as implied by the source's construction of `pH` and `pL` as the
conditional expectations `E[p | p ≥ T]` and `E[p | p < T]` of a strictly positive
continuous density on `[0,1]`; they give `0 < pH` and `pL ≤ pH`, which the source's
Claim 8 (strictly increasing values) needs.

Sources: M. Diamant, S. Baruch, E. Kassem, K. Muhsen, D. Samet, M. Leshno, U. Obolski,
"A game theoretic approach reveals that discretizing clinical information can reduce
antibiotic misuse", Nature Communications 12:1148 (2021), Methods (model, Eqs (4)–(5),
(11)–(17)), Theorems 2, 4, 6 and 9, Claim 8 and Eq (1),
https://doi.org/10.1038/s41467-021-21088-5, PMCID PMC7895914. -/
public theorem_wanted highOnlyProfile_isMarkovPerfect_iff (G : DichotomousGame) (M : ℕ)
    (hα : 0 < G.α) (hr : G.r1 < G.r2) (hM : 1 ≤ M)
    (hq0 : 0 < G.F G.T) (hq1 : G.F G.T < 1)
    (hpL : 0 ≤ G.pL) (hLT : G.pL < G.T) (hTH : G.T ≤ G.pH) (hpH1 : G.pH ≤ 1) :
    IsMarkovPerfect G M highOnlyProfile ↔ G.pH - G.pL ≥ priorProb G

end WantedExt.Biology.CoarsenedSignalEquilibriumWanted
