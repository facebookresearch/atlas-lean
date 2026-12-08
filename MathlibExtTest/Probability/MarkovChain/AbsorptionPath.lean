/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.AbsorptionPath
import MathlibExt.Probability.MarkovChain.AbsorptionProbability
import MathlibExt.Probability.FiniteMarkovChainConstruction

/-!
# Tests for the absorption of a finite Markov chain along its paths

* The coordinate process under the canonical Markov law of a stochastic matrix `P` started at `i`
  is at `j` at time `t` with probability `P^t(i, j)`.
* Started at an absorbing state, that process visits it with probability `1`.
-/

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.FiniteMarkovChain
open MathlibExt.Probability.MarkovChainConstruction

namespace MathlibExtTest.Probability.MarkovChain.AbsorptionPath

/-- The canonical chain of `P` started at `i` is at `j` at time `t` with probability
`P^t(i, j)`. -/
example {M : ℕ} (P : StochasticMatrix M) (i j : Fin (M + 1)) (t : ℕ) :
    (markovChainMeasure (finiteChainKernel P) (Measure.dirac i)).real {ω | ω t = j} =
      P.matPow t i j :=
  (isFiniteMarkovChain_markovChainMeasure P i).measureReal_eq_matPow
    (ae_eval_zero_markovChainMeasure P i) t j

/-- The canonical chain of `P` started at an absorbing state `a` visits `a` with probability
`1`. -/
example {M : ℕ} (P : StochasticMatrix M) {a : Fin (M + 1)} (ha : P.prob a a = 1) :
    (markovChainMeasure (finiteChainKernel P) (Measure.dirac a)).real {ω | ∃ t, ω t = a} = 1 := by
  rw [(isFiniteMarkovChain_markovChainMeasure P a).measureReal_exists_eq_absorptionProb
    (ae_eval_zero_markovChainMeasure P a) ha]
  have h := Matrix.limUnder_pow_apply_self_of_absorbing P.toMatrix_mem_rowStochastic (z := a) ha
  simpa [StochasticMatrix.absorptionProb, StochasticMatrix.matPow_eq_pow] using h

end MathlibExtTest.Probability.MarkovChain.AbsorptionPath
