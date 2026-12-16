/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Games.VASSMarkov

/-!
# VASS Markov decision processes and qualitative reachability

The qualitative winning notions form a strict hierarchy for both control-state objectives.
-/

@[expose] public section

namespace Cslib.VASSMarkovWanted

open Cslib.Games.VASSMarkov

/-- **Sure, almost-sure and limit-sure winning in VASS-MDPs form a strict hierarchy.** For every
finite positive-dimensional weighted VASS-MDP, sure winning implies almost-sure winning, which
implies limit-sure winning. Both inclusions are strict, for reachability and for repeated
reachability, over the class of finite VASS-MDP tables.

The imported `Model` supplies natural counter configurations, signed updates enabled
exactly when their sums are nonnegative, the control-state ownership partition,
and positive integer weights normalized over enabled transitions. Its `Strategy`
uses the entire finite labeled history. Its `Outcome` and `outcomeMeasure` encode
maximal plays and their induced cylinder probability measure. Finite maximal plays
are padded by repeating the unchanged terminal history; `event .repeated` excludes
this padding. `DeadlockFree`, `IsPVASS`, and `IsOneVASS` give the three subclasses.
Weights on controller edges are unused and may be set to one. The existential
instances use `Fin k` control states, finite edge tables, an initial natural counter
vector, and a target state; signed vectors and positive weights can be written in binary.
Limit-sure winning uses a supremum and does not require attainment.

Source: P. A. Abdulla, R. Ciobanu, R. Mayr, A. Sangnier and J. Sproston,
"Qualitative analysis of VASS-induced MDPs", FoSSaCS 2016, LNCS 9634,
pp. 319–334, doi:10.1007/978-3-662-49630-5_19; arXiv:1512.08824v2,
Section 2, Definitions 1–3 and Section 2.3. -/
public theorem_wanted vass_mdp_qualitative_reachability_wanted :
    (∀ {Q : Type*} [Finite Q] [DecidableEq Q] {n : ℕ}
      (M : Model Q n) (o : Model.Objective) (c₀ : Config Q n) (qF : Q),
      (M.Sure o c₀ qF → M.AlmostSure o c₀ qF) ∧
      (M.AlmostSure o c₀ qF → M.LimitSure o c₀ qF)) ∧
    (∀ o : Model.Objective,
      (∃ (k n : ℕ) (M : Model (Fin k) n) (c₀ : Config (Fin k) n) (qF : Fin k),
        M.AlmostSure o c₀ qF ∧ ¬M.Sure o c₀ qF) ∧
      (∃ (k n : ℕ) (M : Model (Fin k) n) (c₀ : Config (Fin k) n) (qF : Fin k),
        M.LimitSure o c₀ qF ∧ ¬M.AlmostSure o c₀ qF))

end Cslib.VASSMarkovWanted
