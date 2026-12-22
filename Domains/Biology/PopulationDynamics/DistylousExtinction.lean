/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Extinction probabilities of a distylous self-incompatible population

Billiard and Tran model a diploid population with two compatible genotype classes under distyly.
The counts `(N¹¹, N¹²)` form a continuous-time Markov chain in which every plant dies at rate `d`
and, in Wright's model, produces offspring at rate `r̄`; an offspring has either genotype with
probability `1/2`. The population is doomed once either genotype disappears, and the extinction
probabilities `p i j` satisfy a first-step recursion with boundary value `1`.

This module formalizes the first-step recursion and the algebraic facts about it:

* `deathWeightA`, `deathWeightB` and `birthWeight`: the embedded-chain transition probabilities in
  the open quadrant `i, j ≥ 1` (reproduction stops on an axis in the original model).
* `weights_sum`: the four algebraic expressions sum to `1` whenever `i + j > 0`, axes included.
* `IsExtinctionSolution`: the recursion with its boundary condition.
* `total_size_isRecursion`: `p i j = (d / r)^(i + j)` satisfies the recursion in the interior for
  all positive rates. It is the extinction probability of the total size, a linear birth–death
  process, for `r ≥ d`, with a nontrivial bound only for `r > d`; for `r < d` that probability is
  `1`, while this function can exceed `1`.
* `lower_le_upper`, `upper_le_one`, `upper_boundary_left`, `upper_boundary_bottom`: for
  `0 < q ≤ 1`, the lower bound `q^(i+j)` is at most the upper bound `q^i + q^j − q^(i+j)`, which
  is at most `1` and equals `1` on the boundary. The upper bound comes from a coupling in the
  source and is not in general an exact solution of the recursion.

That the extinction probabilities are the minimal nonnegative solution, the threshold `r ≤ d` for
almost-sure extinction, the lower and upper bounds as inequalities between extinction
probabilities, the large-population limit, and the fecundity-selection model need the Markov chain
and a comparison argument that this module does not contain; they are left as follow-up work and
are not stated here.

## References

* S. Billiard and V. C. Tran, "A general stochastic model for sporophytic self-incompatibility",
  J. Math. Biol. 64 (2012) 163–210 (preprint arXiv:1010.2984), Sections 2.1–2.4 and 4.1.
-/

namespace Domains.Biology.PopulationDynamics.DistylousExtinction

/-- The algebraic weight `d i / ((r + d)(i + j))`; for positive rates at a state with `i, j ≥ 1`,
this is the next-event probability of a `{1,1}` death.

Source: S. Billiard and V. C. Tran, "A general stochastic model for sporophytic
self-incompatibility", J. Math. Biol. 64 (2012) 163–210, arXiv:1010.2984v1 §4.1,
Proposition 4.1(i), Eq. (4.3) (the recursion for the extinction probabilities). -/
noncomputable def deathWeightA (r d : ℝ) (i j : ℕ) : ℝ := d * i / ((r + d) * (i + j))

/-- The algebraic weight `d j / ((r + d)(i + j))`; for positive rates at a state with `i, j ≥ 1`,
this is the next-event probability of a `{1,2}` death.

Source: S. Billiard and V. C. Tran, J. Math. Biol. 64 (2012) 163–210, arXiv:1010.2984v1 §4.1,
Proposition 4.1(i), Eq. (4.3) (the recursion for the extinction probabilities). -/
noncomputable def deathWeightB (r d : ℝ) (i j : ℕ) : ℝ := d * j / ((r + d) * (i + j))

/-- The algebraic weight `r / (2 (r + d))`; for positive rates while both genotypes are present,
this is the next-event probability of a birth of one specified genotype.

Source: S. Billiard and V. C. Tran, J. Math. Biol. 64 (2012) 163–210, arXiv:1010.2984v1 §4.1,
Proposition 4.1(i), Eq. (4.3) (the recursion for the extinction probabilities). -/
noncomputable def birthWeight (r d : ℝ) : ℝ := r / (2 * (r + d))

/-- **The four transition probabilities of the embedded chain sum to one.** For `r, d > 0` and a
state with `i + j > 0`, the two death probabilities and the two birth probabilities sum to `1`.
This is the normalization of the algebraic expressions, axes included; as transition probabilities
they describe the open quadrant, since reproduction stops on an axis in the original model.

Derived here. -/
theorem weights_sum {r d : ℝ} (hr : 0 < r) (hd : 0 < d) {i j : ℕ} (hij : 0 < i + j) :
    deathWeightA r d i j + deathWeightB r d i j + birthWeight r d + birthWeight r d = 1 := by
  have h1 : (0 : ℝ) < i + j := by exact_mod_cast hij
  unfold deathWeightA deathWeightB birthWeight
  field_simp
  ring

/-- The first-step recursion with boundary value `1` for the extinction probabilities `p i j`:
`p 0 j = p i 0 = 1` and, for `i, j ≥ 1`,
`p i j = A p (i−1) j + B p i (j−1) + b p i (j+1) + b p (i+1) j`.

Source: S. Billiard and V. C. Tran, J. Math. Biol. 64 (2012) 163–210, arXiv:1010.2984v1 §4.1,
Eq. (4.2) (the boundary condition) and Proposition 4.1(i), Eq. (4.3) (the recursion). The locators
are those of the preprint v1; the journal numbering was not checked. -/
def IsExtinctionSolution (r d : ℝ) (p : ℕ → ℕ → ℝ) : Prop :=
  (∀ j, p 0 j = 1) ∧ (∀ i, p i 0 = 1) ∧
    ∀ i j, 1 ≤ i → 1 ≤ j →
      p i j = deathWeightA r d i j * p (i - 1) j + deathWeightB r d i j * p i (j - 1)
        + birthWeight r d * p i (j + 1) + birthWeight r d * p (i + 1) j

/-- **The total-size power function solves the interior recursion.** For `r, d > 0` and
`q = d / r`, the function `p i j = q ^ (i + j)` satisfies the first-step recursion for every
`i, j ≥ 1`, for all positive rates. It is the comparison extinction probability of the total size,
a linear birth–death process with rates `r` and `d`, for `r ≥ d` (at `r = d` it is the constant
`1`); only `r > d` gives the nontrivial lower bound of Proposition 4.2(ii). For `r < d` the
function can exceed `1` and is not a probability. Its axis values are `q ^ j` and `q ^ i`, so it
satisfies the full boundary condition of `IsExtinctionSolution` if and only if `q = 1`.

Derived here: the source obtains this function as the extinction probability of the total size and
uses it as the lower bound; that it solves the recursion is verified here by direct computation.

Source: S. Billiard and V. C. Tran, J. Math. Biol. 64 (2012) 163–210, arXiv:1010.2984v1 §4.1,
Proposition 4.1(i), Eq. (4.3) (the recursion), and Proposition 4.3(i) (the total-size comparison for
the lower bound). The locators are those of the preprint v1; the journal numbering was not
checked. -/
theorem total_size_isRecursion {r d : ℝ} (hr : 0 < r) (hd : 0 < d) (i j : ℕ) :
    (d / r) ^ (i + 1 + (j + 1)) =
      deathWeightA r d (i + 1) (j + 1) * (d / r) ^ (i + (j + 1))
        + deathWeightB r d (i + 1) (j + 1) * (d / r) ^ (i + 1 + j)
        + birthWeight r d * (d / r) ^ (i + 1 + (j + 1 + 1))
        + birthWeight r d * (d / r) ^ (i + 1 + 1 + (j + 1)) := by
  have hij : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨q, rfl⟩ : ∃ q, d = q * r := ⟨d / r, by field_simp⟩
  have hq : 0 < q := pos_of_mul_pos_left hd hr.le
  have hqr : q * r / r = q := by field_simp
  have hrd : (0 : ℝ) < r + q * r := by positivity
  rw [hqr]
  unfold deathWeightA deathWeightB birthWeight
  push_cast
  field_simp
  ring

/-- The source's upper bound `q ^ i + q ^ j − q ^ (i + j)`, with `q = d / r`: the probability that
at least one of two independent linear birth–death processes started from `i` and `j` plants dies
out. That interpretation needs `r > d` (the critical endpoint also gives `1`).

Source: S. Billiard and V. C. Tran, J. Math. Biol. 64 (2012) 163–210, arXiv:1010.2984v1 §4.1,
Proposition 4.2, Eq. (4.5) (the bounds), and Proposition 4.5, Eqs. (4.17)–(4.19) (the upper bound
by coupling). -/
noncomputable def upperBound (q : ℝ) (i j : ℕ) : ℝ := q ^ i + q ^ j - q ^ (i + j)

/-- **The lower bound is at most the upper bound.** For `0 < q ≤ 1`,
`q ^ (i + j) ≤ q ^ i + q ^ j − q ^ (i + j)`.

Derived here from `q ^ (i + j) ≤ q ^ i` and `q ^ (i + j) ≤ q ^ j`. -/
theorem lower_le_upper {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (i j : ℕ) :
    q ^ (i + j) ≤ upperBound q i j := by
  have h1 : q ^ (i + j) ≤ q ^ i := pow_le_pow_of_le_one hq.le hq1 (Nat.le_add_right i j)
  have h2 : q ^ (i + j) ≤ q ^ j := pow_le_pow_of_le_one hq.le hq1 (Nat.le_add_left j i)
  unfold upperBound
  linarith

/-- The upper bound is at most `1` for `0 ≤ q ≤ 1`, since `1 − (q^i + q^j − q^(i+j)) =
(1 − q^i)(1 − q^j) ≥ 0`.

Derived here. -/
theorem upper_le_one {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (i j : ℕ) : upperBound q i j ≤ 1 := by
  have h1 : q ^ i ≤ 1 := pow_le_one₀ hq hq1
  have h2 : q ^ j ≤ 1 := pow_le_one₀ hq hq1
  unfold upperBound
  rw [pow_add]
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

/-- The upper bound equals `1` when `i = 0`: the population has already lost a genotype.

Derived here. -/
theorem upper_boundary_left (q : ℝ) (j : ℕ) : upperBound q 0 j = 1 := by
  unfold upperBound
  simp

/-- The upper bound equals `1` when `j = 0`.

Derived here. -/
theorem upper_boundary_bottom (q : ℝ) (i : ℕ) : upperBound q i 0 = 1 := by
  unfold upperBound
  simp

end Domains.Biology.PopulationDynamics.DistylousExtinction
