/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.PseudoentropyExtraction
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# The two extraction errors add with the same sign

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §7.8, Problem 7.14(1), p. 278, asks for an additive upper bound. The
biased binary laws below witness equality rather than just verifying that upper bound. -/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

open MathlibExt.InformationTheory.PseudoentropyExtraction Real

namespace PseudoentropyExtractionTest

/-- **Sharp additive loss with two positive errors.** Let $p$ be the law on Booleans giving
probability $7/8$ to true, and let $k=\log_2(4/3)$. Then $p$ has pseudoentropy at least $k$ with
error $1/8$ against all tests, although $p$ gives true a probability above the cap $2^{-k}=3/4$.
With a single seed, identity extraction has error at most $1/4$ for *every* law whose atoms are
at most $2^{-k}$ and every test of the seed and output. For $p$, the identity test's gap from
uniform is exactly $3/8=1/8+1/4$.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Problem 7.14(1), p. 278, asks for error addition. The specific
finite sharpness example and its checks over all tests and capped laws are supplied here. -/
theorem sharp :
    let k := logb 2 (4/3)
    let p : Law Bool := ⟨fun x ↦ if x then 7/8 else 1/8, fun x ↦ by cases x <;> norm_num,
      by norm_num [Fintype.sum_bool]⟩
    let E := fun (x : Bool) (_ : Unit) ↦ x
    Pseudo p Set.univ k (1/8) ∧ (2 : ℝ) ^ (-k) < p.mass true ∧
      (∀ (q : Law Bool), (∀ x, q.mass x ≤ (2 : ℝ) ^ (-k)) → ∀ D : Unit → Bool → Bool,
        |realTest q (uniform Unit) E D - ideal (uniform Unit) D| ≤ 1/4) ∧
      |realTest p (uniform Unit) E (fun _ x ↦ x) - ideal (uniform Unit) (fun _ x ↦ x)| = 3/8 := by
  intro k p E
  let w : Law Bool := ⟨fun x ↦ if x then 3/4 else 1/4, fun x ↦ by cases x <;> norm_num,
    by norm_num [Fintype.sum_bool]⟩
  have hc : (2 : ℝ)^(-k) = 3/4 := by
    rw [rpow_neg (by norm_num : (0 : ℝ) ≤ 2), show k = logb 2 (4/3) from rfl,
      rpow_logb (by norm_num) (by norm_num) (by norm_num)]; norm_num
  refine ⟨⟨w, fun x ↦ ?_, fun D _ ↦ ?_⟩, ?_, ?_, ?_⟩
  · cases x <;> norm_num [w, hc]
  · cases h : D true <;> cases h' : D false <;> norm_num [accept, avg, Fintype.sum_bool, w, p, h,h']
  · norm_num [hc,p]
  · intro q h D; rw [hc] at h
    have ht := q.total; rw [Fintype.sum_bool] at ht
    cases h1 : D () true <;> cases h2 : D () false <;>
      norm_num [realTest, ideal, accept, avg, uniform, E, Fintype.sum_bool, h1, h2, abs_le] <;>
      constructor <;> linarith [h true, h false]
  · norm_num [realTest, ideal, accept, avg, uniform, E, Fintype.sum_bool, p]

/-- **A uniform output can fail when the seed is revealed.** Outputting the fair seed itself
passes every hidden-output test perfectly, but the test for equality to the seed distinguishes
it from an independent fair output with advantage one half. No input randomness is used.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Problem 7.14(1), p. 278, asks about a hidden uniform seed. This
finite diagnostic explains why the tagged extension needs a stronger extraction hypothesis. -/
theorem visible_seed (p : Law Unit) :
    let E := fun (_ : Unit) (s : Bool) ↦ s
    let u := uniform Bool
    let sameBit := fun s b : Bool ↦ decide (s = b)
    (∀ D : Bool → Bool, realTest p u E (fun _ ↦ D) = ideal u (fun _ ↦ D)) ∧
      |realTest p u E sameBit - ideal u sameBit| = 1 / 2 := by
  intro E u sameBit
  have hp : p.mass () = 1 := by simpa using p.total
  constructor
  · intro D; cases h : D true <;> cases h' : D false <;>
      norm_num [realTest, ideal, accept, avg, E, u, uniform, Fintype.sum_bool, hp, h, h']
  · norm_num [realTest, ideal, accept, avg, E, u, uniform, sameBit, Fintype.sum_bool, hp]

end PseudoentropyExtractionTest
