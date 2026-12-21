/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Identifying Bernoulli rates by thinning

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§8.1, Definition 8.3, p. 288. Vadhan optimizes tails for independent heterogeneous trials under a
constraint. Here the rates are fixed and recovered from exact probabilities; no finite-sample
estimator is claimed.
-/

@[expose] public section
namespace MathlibExt.Probability.ZeroHitThinningIdentification
open Finset Polynomial

/-- **Miss probability after independently thinning successes.** For a finite multiset of reals
and a real $t$, the product of $1-ta$ over all occurrences of $a$ in the multiset, counted with
multiplicity; the empty product is $1$. When the trials are independent, each rate and $t$ lie
in $[0,1]$ and retention is independent, it is the chance of retaining no successes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§8.1, Definition 8.3, p. 288. Vadhan considers sums of independent Bernoulli trials with
different means. The displayed product here uses independent thinning at a chosen retention rate.
-/
noncomputable def miss (p : Multiset ℝ) (t : ℝ) := (p.map (fun a ↦ 1-t*a)).prod

private noncomputable def poly (p : Multiset ℝ) : ℝ[X] := (p.map (fun a ↦ X-C a)).prod

/-- **A finite grid of zero-hit probabilities identifies all trial rates.** Two
lists of the same known length are treated as multisets. For each of more than that many
distinct real values $z\ge1$, independently retain each success with probability $1/z$.
Equality of the exact miss probabilities at all these retentions is equivalent to equality
of the two rate multisets, even with repeated or zero rates. The probability interpretation
requires all rates in $[0,1]$; the polynomial identification itself needs no such restriction.
This is an exact observation statement, not a sample-complexity bound.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§8.1, Definition 8.3, p. 288. Vadhan defines a supremum over gridded Bernoulli rates for a tail
problem. This inverse result identifies fixed parameters by evaluating no-hit probabilities, not
by maximizing a tail. -/
theorem identify (p q : Multiset ℝ) (grid : Finset ℝ) (same : p.card = q.card)
    (enough : p.card < grid.card) (valid : ∀ z ∈ grid, 1 ≤ z) :
    (∀ z ∈ grid,miss p (1/z)=miss q (1/z)) ↔ p=q := by
  classical
  have pc (a : ℝ) (v : Multiset ℝ) : poly (a ::ₘ v)=(X-C a)*poly v := by simp [poly]
  have mc (a z : ℝ) (v : Multiset ℝ) : miss (a ::ₘ v) z=(1-z*a)*miss v z := by simp [miss]
  have mon (v : Multiset ℝ) : (poly v).Monic := by
    induction v using Multiset.induction_on with
    | empty => simp [poly]
    | cons a v ih => rw [pc]; exact (monic_X_sub_C a).mul ih
  have deg (v : Multiset ℝ) : (poly v).natDegree=v.card := by
    induction v using Multiset.induction_on with
    | empty => simp [poly]
    | cons a v ih =>
      rw [pc,natDegree_mul (X_sub_C_ne_zero _) (mon v).ne_zero,natDegree_X_sub_C,ih]
      simp [Nat.add_comm]
  have evalP (v : Multiset ℝ) (z : ℝ) (hz : z ≠ 0) : (poly v).eval z=z^v.card*miss v (1/z) := by
    induction v using Multiset.induction_on with
    | empty => simp [poly,miss]
    | cons a v ih => rw [pc,eval_mul,eval_sub,eval_X,eval_C,ih,Multiset.card_cons,pow_succ,mc]
                     field_simp
  constructor
  · intro obs
    have atGrid (z : ℝ) (hz : z ∈ grid) : (poly p).eval z=(poly q).eval z := by
      have nz : z ≠ 0 := by linarith [valid z hz]
      rw [evalP p z nz,evalP q z nz,same,obs z hz]
    have eq : poly p=poly q := eq_of_natDegree_lt_card_of_eval_eq' _ _ grid atGrid
      (by simp only [deg,← same,max_self]; exact enough)
    simpa only [poly,roots_multiset_prod_X_sub_C] using congrArg roots eq
  · rintro rfl z _; rfl

end MathlibExt.Probability.ZeroHitThinningIdentification
