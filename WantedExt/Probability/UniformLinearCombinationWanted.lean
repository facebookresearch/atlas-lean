/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fintype.Pi
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform

/-!
# Uniform linear combinations over finite fields
-/

public section

open scoped BigOperators ENNReal

namespace WantedExt.Probability.UniformLinearCombinationWanted

open Classical in
/-- A linear combination of a uniformly sampled vector over a finite field is uniformly
distributed on the field whenever its fixed coefficient vector has a nonzero coordinate.
Its probability of equaling any prescribed target, including zero, is exactly the reciprocal
of the field cardinality, computed in the extended nonnegative reals.

Sources: R. Motwani and P. Raghavan, *Randomized Algorithms*, Cambridge University Press (1995);
O. Goldreich, *Computational Complexity: A Conceptual Perspective*, Cambridge University Press
(2008). -/
theorem_wanted uniformLinearCombination
    {F I : Type*} [Field F] [Fintype F] [Fintype I]
    (d : I → F) (i₀ : I) (hd : d i₀ ≠ 0) :
    let p := (PMF.uniformFintype (I → F)).map (fun r => ∑ i, r i * d i)
    p = PMF.uniformFintype F ∧ ∀ t : F, p t = 1 / (Fintype.card F : ℝ≥0∞)

end WantedExt.Probability.UniformLinearCombinationWanted
