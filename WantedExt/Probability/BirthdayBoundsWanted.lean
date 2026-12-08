/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Probability.UniformRepeatProbability

set_option autoImplicit false

public section

namespace PMF

/-- For any law `p` on a nonempty finite alphabet of size `n`, the probability of a repeat
among `k` independent samples is at least `1 - exp (-k * (k - 1) / (2 * n))`, which is at
least `min (k * (k - 1) / (4 * n)) 0.63`. For the uniform law, it is at most
`1 - exp (-k * (k - 1) / n)` when `k < n / 2`.

Source: Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, version 0.6,
2023, Appendix B, Theorem B.1 and Corollary B.2.

Here `n = Fintype.card α`, `k : ℕ` is arbitrary (including zero), and repeat probability is
`(p.iidRepeatProbability k).toReal`, the probability of a noninjective tuple `Fin k → α`.
All quotients and subtractions in the probability bounds and `k < n / 2` are real arithmetic.
Nonemptiness ensures `n > 0` and makes the uniform law available. The proved prerequisites are
`iidRepeatProbability_uniform_minimizes_holds` and
`Cslib.Crypto.Birthday.one_sub_exp_le_collisionProb`. -/
theorem_wanted iidRepeatProbability_birthday_bounds
    (α : Type*) [Fintype α] [Nonempty α] (p : PMF α) (k : ℕ) :
    1 - Real.exp (-((k : ℝ) * ((k : ℝ) - 1) / (2 * (Fintype.card α : ℝ)))) ≤
        (p.iidRepeatProbability k).toReal ∧
      min ((k : ℝ) * ((k : ℝ) - 1) / (4 * (Fintype.card α : ℝ))) (0.63 : ℝ) ≤
        1 - Real.exp (-((k : ℝ) * ((k : ℝ) - 1) / (2 * (Fintype.card α : ℝ)))) ∧
      ((k : ℝ) < (Fintype.card α : ℝ) / 2 →
        ((uniformFintype α).iidRepeatProbability k).toReal ≤
          1 - Real.exp (-((k : ℝ) * ((k : ℝ) - 1) / (Fintype.card α : ℝ))))

end PMF
