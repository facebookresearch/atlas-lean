/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.InformationTheory.FeedbackDMC

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace InformationTheory.FeedbackDMC

variable {A B : Type*} [Fintype B]

/-- **Feedback does not increase the capacity of a discrete memoryless channel.** For a stationary
channel on nonempty finite alphabets, the vanishing-error capacities of fixed-length codes with
and without noiseless causal output feedback both equal $\sup_{P_X} I(X;Y)$ in bits per use.
At each error tolerance the rate is the blocklength liminf of the largest achievable log message
size divided by blocklength, with average error for a uniform message. Neither zero-error capacity
nor variable-length feedback coding is asserted.

Source: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to
Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication
version of August 16, 2024, Definitions 23.1–23.2 and Theorem 23.3, discrete memoryless channel
case; the same authors' [MIT 6.441 notes, Spring
2016](https://ocw.mit.edu/courses/6-441-information-theory-spring-2016/pages/lecture-notes/),
§21.1, Definitions 21.1–21.2 and Theorem 21.1. -/
theorem_wanted feedback_dmc_capacity [Fintype A] [Nonempty A] (W : A → PMF B) :
    let C := ENNReal.ofReal (⨆ p : PMF A,
      finiteMutualInformation (p.bind fun a => (W a).map (Prod.mk a)))
    Tendsto (rate W true) (𝓝[>] (0 : ℝ)) (𝓝 C) ∧ Tendsto (rate W false) (𝓝[>] (0 : ℝ)) (𝓝 C)

end InformationTheory.FeedbackDMC
