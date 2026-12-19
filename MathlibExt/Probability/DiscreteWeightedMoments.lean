/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Ring

/-! # Translating moments of a weighted sequence -/

@[expose] public section

namespace ProbabilityTheory

/-- Given real weights `w n`, a shift `c : ℝ` and natural orders `s, k`, suppose the series
`∑ n^(i+k) w n` has sum `M (i+k)` for each `0 ≤ i ≤ s`. The series of `(n+c)^s n^k w n`
then has the binomially translated sum `∑_{j=0}^s choose(s,j) c^j M(s-j+k)`.
The weights need not be nonnegative or normalized; powers of order zero include `0^0 = 1`.

Sources: binomial theorem; derived here. The shift by `-1` with `k=1` occurs in Martin Jansen,
arXiv:1403.3265v1, §4.3, Lemma 4.1. -/
theorem hasSum_shifted_discrete_moment (w M : ℕ → ℝ) (c : ℝ) (s k : ℕ)
    (hm : ∀ i ≤ s, HasSum (fun n : ℕ => (n : ℝ) ^ (i + k) * w n) (M (i + k))) :
    HasSum (fun n : ℕ => ((n : ℝ) + c) ^ s * (n : ℝ) ^ k * w n)
      (∑ j ∈ Finset.range (s + 1), (s.choose j : ℝ) * c ^ j * M (s - j + k)) := by
  apply (hasSum_sum (s := Finset.range (s + 1)) (fun j _ =>
    (hm (s - j) (Nat.sub_le _ _)).mul_left ((s.choose j : ℝ) * c ^ j))).congr_fun
  intro n
  rw [add_comm (n : ℝ) c, add_pow, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_add]
  ring

end ProbabilityTheory
