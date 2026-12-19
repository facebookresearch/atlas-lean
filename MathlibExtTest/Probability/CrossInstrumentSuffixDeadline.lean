/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CrossInstrumentSuffixDeadline
import Mathlib.Tactic

/-! # A finite deadline for cross-instrument conditional forecasts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan studies successive powers of one regular walk. The product-state bound for repeated observations in different instruments is local. -/

namespace CrossInstrumentSuffixDeadlineTest
open MathlibExt.Probability.CrossInstrumentSuffixDeadline Finset

-- The state records the last two observed bits and the score reads the older one.
private def K (p : ℝ) (a : Bool) (s t : Bool × Bool) :=
  if t=(a,s.1) then (if a then p else 1-p) else 0
private def older (s : Bool × Bool) : ℝ := if s.2 then 1 else 0

private theorem scan (p : ℝ) (a : Bool) (f : Bool × Bool → ℝ) (s) :
    (∑ t,K p a s t*f t)=(if a then p else 1-p)*f (a,s.1) := by
  simp [K,ite_mul]

-- At two observations the normalized payoffs agree for any starts and either
-- observed word, though the instruments use different probabilities for both bits.
example (a b : Bool) (s t : Bool × Bool) :
    readout (K (1/2)) older [a,b] s*readout (K (3/4)) (fun _ ↦ 1) [a,b] t =
    readout (K (1/2)) (fun _ ↦ 1) [a,b] s*readout (K (3/4)) older [a,b] t := by
  simp only [readout,scan]; ring

example : readout (K (1/2)) older [true] (true,false)*
      readout (K (3/4)) (fun _ ↦ 1) [true] (false,true)=3/8 ∧
    readout (K (3/4)) older [true] (false,true)=0 := by
  simp only [readout,scan]; norm_num [older]

end CrossInstrumentSuffixDeadlineTest
