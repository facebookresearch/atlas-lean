/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ReversibleProposalEnergyEnvelope
import Mathlib.Tactic

/-! # Optimal reversible movement under proposal caps

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, transition matrices, pp. 35–37; §2.4.4, Markov chain Monte Carlo, p. 40. Vadhan discusses walk matrices and MCMC sampling. For nonnegative reversible flows with the given row masses, the energy domination combines Peskun's off-diagonal ordering, as in L. Tierney, *A note on Metropolis–Hastings kernels for general state spaces*, Ann. Appl. Probab. 8 (1998), 1–9, §3 (Lemma 3, p. 5), with the maximality of the Metropolis–Hastings acceptance probability among reversible kernels with a given proposal (same section, p. 7, attributed there to Peskun). The equality conditions and the extension to competing tables that need not be nonnegative or have the given row masses are proved here; whether earlier sources state them has not been checked. This is not a claim of fastest total-variation mixing. -/

open MathlibExt.Probability.ReversibleProposalEnergyEnvelope Finset
namespace ReversibleProposalEnergyEnvelopeTest
-- A proposal has flows three and one in opposite directions. Reversibility permits
-- just one in each direction, sending the two unused units to the first state's loop.
private def c (i j : Bool) : ℝ := if i=j then 0 else if i then 1 else 3
example : envelope c false true=1 ∧ envelope c false false=2 := by
  norm_num [envelope,c,Fintype.sum_bool]
end ReversibleProposalEnergyEnvelopeTest
