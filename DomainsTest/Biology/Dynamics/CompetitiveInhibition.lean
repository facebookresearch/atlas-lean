/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.CompetitiveInhibition
import Mathlib.Tactic.NormNum

/-!
# Tests for competitive-inhibition rates

All six coordinates are checked at positive concentrations, first with five positive rate
constants and then with zero substrate unbinding and the other four rate constants positive.
Both tests specialize `massActionField_eq_rates` and evaluate its rate expressions. A final
example applies `isSolution_zero_inhibitor_iff` to arbitrary trajectories and rate constants.

Sources: J. Eilertsen, S. Schnell and S. Walcher, "Natural parameter conditions for singular
perturbations of chemical and biochemical reaction networks", Bull. Math. Biol. 85 (2023),
article 48, https://doi.org/10.1007/s11538-023-01150-7; Section 6.3, Eqs. (74) and (75) of
arXiv:2211.10836v2 (2023), https://arxiv.org/abs/2211.10836v2 (the irreversible
competitive-inhibition network (74) and its mass-action system (75)).
-/

namespace DomainsTest.Biology.CompetitiveInhibition

open WantedExt.Biology.CompetitiveInhibitionWanted
open MathlibExt.Biology.Dynamics.MichaelisMenten

private def state : Species → ℝ
  | .S => 13
  | .I => 17
  | .E => 19
  | .ES => 23
  | .EI => 29
  | .P => 31

example :
    competitiveInhibition.massActionField (rateConstants 2 3 5 7 11) state .S = -425 ∧
    competitiveInhibition.massActionField (rateConstants 2 3 5 7 11) state .I = -1942 ∧
    competitiveInhibition.massActionField (rateConstants 2 3 5 7 11) state .E = -2252 ∧
    competitiveInhibition.massActionField (rateConstants 2 3 5 7 11) state .ES = 310 ∧
    competitiveInhibition.massActionField (rateConstants 2 3 5 7 11) state .EI = 1942 ∧
    competitiveInhibition.massActionField (rateConstants 2 3 5 7 11) state .P = 115 := by
  have h := massActionField_eq_rates 2 3 5 7 11
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) state
  norm_num [state, substrateRate, complexRate] at h
  exact h

example :
    competitiveInhibition.massActionField (rateConstants 2 0 5 7 11) state .S = -494 ∧
    competitiveInhibition.massActionField (rateConstants 2 0 5 7 11) state .I = -1942 ∧
    competitiveInhibition.massActionField (rateConstants 2 0 5 7 11) state .E = -2321 ∧
    competitiveInhibition.massActionField (rateConstants 2 0 5 7 11) state .ES = 379 ∧
    competitiveInhibition.massActionField (rateConstants 2 0 5 7 11) state .EI = 1942 ∧
    competitiveInhibition.massActionField (rateConstants 2 0 5 7 11) state .P = 115 := by
  have h := massActionField_eq_rates 2 0 5 7 11
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) state
  norm_num [state, substrateRate, complexRate] at h
  exact h

example (k₁ kb k₂ k₃ kb₃ : ℝ) (s e c p : ℝ → ℝ) :
    WantedExt.Biology.CompetitiveInhibitionWanted.IsSolution
        k₁ kb k₂ k₃ kb₃ s (fun _ => 0) e c (fun _ => 0) p ↔
      MathlibExt.Biology.Dynamics.MichaelisMenten.IsSolution k₁ kb k₂ s c e p :=
  isSolution_zero_inhibitor_iff k₁ kb k₂ k₃ kb₃ s e c p

end DomainsTest.Biology.CompetitiveInhibition
