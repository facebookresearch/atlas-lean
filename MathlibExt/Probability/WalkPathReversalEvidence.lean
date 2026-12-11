/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Path evidence for time reversal

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and transition matrices, pp. 35–36. Vadhan defines finite graph walks and
row evolution. The path likelihood identity and its stationary information rate are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.WalkPathReversalEvidence
open Finset
variable {I : Type*}

/-- **Forward and reverse path factors.** For a start and a list of subsequent states,
return the forward transition product and the reversed product including terminal initial
mass. Multiplying the first factor by the actual initial mass gives the complete forward
path weight. Include both initial masses to avoid an erroneous boundary correction.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and transition matrices, pp. 35–36. Vadhan evolves a finite row law.
These path factors for comparing opposite traversals are defined here. -/
noncomputable def factors (P : I → I → ℝ) (μ : I → ℝ) (i : I) : List I → ℝ × ℝ
  | [] => (1,μ i)
  | j::L => let q := factors P μ j L; (P i j*q.1,P j i*q.2)

/-- **Edge evidence.** Take the natural logarithm of the ratio of the two oriented edge
flows. Interchanging the ends reverses the sign when both flows are positive.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and transition matrices, pp. 35–36. The source defines graph-walk
transitions. This signed statistic compares stationary forward and backward flows. -/
noncomputable def edge (P : I → I → ℝ) (μ : I → ℝ) (i j : I) := Real.log ((μ i*P i j)/(μ j*P j i))

/-- **Sum along one realized path.** Accumulate the edge log ratios without dividing by
path length. Repeated vertices and self-loops are allowed; a zero-step path contributes zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and transition matrices, pp. 35–36. Vadhan considers finite random walks.
The additive score used here is defined for the reversal comparison. -/
noncomputable def evidence (P : I → I → ℝ) (μ : I → ℝ) (i : I) : List I → ℝ
  | [] => 0
  | j::L => edge P μ i j + evidence P μ j L

/-- **Pathwise likelihood ratio.** If all initial masses and transition entries are
strictly positive, the evidence along a path equals its log forward weight minus its log
reverse weight. This identity is algebraic even for unnormalized weights. No reversibility
assumption is used; positive probabilities make the expression a log likelihood ratio.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and transition matrices, pp. 35–36. The source gives row evolution rather
than a test of time orientation. The telescoping edge evidence is derived here. -/
theorem path (P : I → I → ℝ) (μ : I → ℝ) (p : ∀ i j, 0 < P i j) (m : ∀ i, 0 < μ i)
    (i : I) (L : List I) : evidence P μ i L =
      Real.log (μ i*(factors P μ i L).1) - Real.log (factors P μ i L).2 := by
  have pos (l : List I) (a : I) : 0 < (factors P μ a l).1 ∧ 0 < (factors P μ a l).2 := by
    induction l generalizing a with
    | nil => exact ⟨zero_lt_one,m a⟩
    | cons j l ih => exact ⟨mul_pos (p a j) (ih j).1,mul_pos (p j a) (ih j).2⟩
  induction L generalizing i with
  | nil => simp [evidence,factors]
  | cons j l ih =>
    simp only [evidence,factors,ih,edge,Real.log_div
      (mul_pos (m i) (p i j)).ne' (mul_pos (m j) (p j i)).ne',
      Real.log_mul (m i).ne' (p i j).ne',Real.log_mul (m j).ne' (p j i).ne',
      Real.log_mul (m i).ne' (mul_pos (p i j) (pos l j).1).ne',
      Real.log_mul (p i j).ne' (pos l j).1.ne',Real.log_mul (p j i).ne' (pos l j).2.ne',
      Real.log_mul (m j).ne' (pos l j).1.ne']; ring

/-- **Expected path evidence given the start.** Average one edge score and the expected
remaining evidence over the next state. For stochastic rows this unfolds the expectation
over all paths of a specified length without constructing a path space.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and transition matrices, pp. 35–36. The source uses matrix iteration.
This recursion instead accumulates a signed edge observable. -/
noncomputable def expected [Fintype I] (P : I → I → ℝ) (μ : I → ℝ) : ℕ → I → ℝ
  | 0,_ => 0
  | n+1,i => ∑ j,P i j*(edge P μ i j+expected P μ n j)

/-- **Stationary mean grows linearly with the horizon.** For finite states, if the row
mass is invariant under the transition table, its expected accumulated reversal evidence
is the number of steps times its single-step mean. For the likelihood interpretation take
positive normalized probabilities as in the path identity. There is no independence claim
about successive edge scores along the same trajectory.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and transition matrices, pp. 35–36. Vadhan studies path distributions.
This exact stationary expectation for time-reversal evidence is derived here. -/
theorem rate [Fintype I] (P : I → I → ℝ) (μ : I → ℝ) (stat : ∀ j, (∑ i, μ i * P i j) = μ j)
    (n : ℕ) : (∑ i,μ i*expected P μ n i) = n*(∑ i, ∑ j, μ i*P i j*edge P μ i j) := by
  induction n with
  | zero => simp [expected]
  | succ n ih =>
    conv_lhs => simp only [expected,mul_add,sum_add_distrib,mul_sum,← mul_assoc]
    rw [Nat.cast_succ]
    have eq : (∑ i, ∑ j, μ i*P i j*expected P μ n j) = ∑ j,μ j*expected P μ n j := by
      rw [sum_comm]; simp_rw [← sum_mul,stat]
    rw [eq,ih]; ring

end MathlibExt.Probability.WalkPathReversalEvidence
