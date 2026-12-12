/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.MechanismDesign.OptimalInformationDisclosure
import Mathlib.Tactic

/-!
# Tests for disclosure to a receiver with a uniform outside option

Two equally likely prospects, one profitable to the Sender and worthless to the Receiver, the other
the reverse, so that their payoffs are strictly unordered:

* full pooling gives the Sender $1/4$ and the Receiver $1/8$;
* full separation gives the Sender $0$ and the Receiver $1/4$, and the pool of each signal is its
  prospect.
-/

namespace DomainsTest.Economics.MechanismDesign.OptimalInformationDisclosure

open Convexity Domains.Economics.MechanismDesign.OptimalInformationDisclosure

-- Two equally likely prospects with payoffs `(1, 0)` and `(0, 1)`.
noncomputable def P : DisclosureProblem 2 where
  prob _ := 1 / 2
  profit i := if i = 0 then 1 else 0
  value i := if i = 0 then 0 else 1
  prob_pos _ := by norm_num
  sum_prob := by norm_num [Fin.sum_univ_two]
  value_mem i := by split_ifs <;> norm_num

-- Full pooling: one signal for both prospects.
noncomputable def pooling : DisclosureRule 2 Unit := fun _ => StdSimplex.single ()

-- Full separation: each prospect is shown as itself.
noncomputable def separation : DisclosureRule 2 (Fin 2) := fun i => StdSimplex.single i

-- The two prospects are strictly unordered.
example : StrictlyUnordered (P.payoffs 0) (P.payoffs 1) := by
  simp only [StrictlyUnordered, Unordered, Ordered, DisclosureProblem.payoffs, P]
  norm_num [Prod.le_def]

-- Full pooling sends its signal with probability one.
example : P.signalProb pooling () = 1 := by
  norm_num [DisclosureProblem.signalProb, P, pooling, Fin.sum_univ_two]

-- Full pooling gives the Sender `1 / 4` and the Receiver `1 / 8`.
example : P.senderPayoff pooling = 1 / 4 ∧ P.receiverPayoff pooling = 1 / 8 := by
  norm_num [DisclosureProblem.senderPayoff, DisclosureProblem.receiverPayoff,
    DisclosureProblem.sentSignals, DisclosureProblem.signalProb, DisclosureProblem.posteriorProfit,
    DisclosureProblem.posteriorValue, P, pooling, Fin.sum_univ_two, Finset.filter_true_of_mem]

-- Full separation gives the Sender `0` and the Receiver `1 / 4`.
example : P.senderPayoff separation = 0 ∧ P.receiverPayoff separation = 1 / 4 := by
  norm_num [DisclosureProblem.senderPayoff, DisclosureProblem.receiverPayoff,
    DisclosureProblem.sentSignals, DisclosureProblem.signalProb, DisclosureProblem.posteriorProfit,
    DisclosureProblem.posteriorValue, P, separation, Fin.sum_univ_two, Finsupp.single_apply,
    Finset.filter_true_of_mem]

-- Under full separation the pool of each signal is its prospect.
example (i : Fin 2) : pool separation i = {i} := by
  ext j
  by_cases h : j = i
  · subst h
    simp [pool, separation, StdSimplex.weights_single]
  · simp [pool, separation, StdSimplex.weights_single, Finsupp.single_apply, h]

end DomainsTest.Economics.MechanismDesign.OptimalInformationDisclosure
