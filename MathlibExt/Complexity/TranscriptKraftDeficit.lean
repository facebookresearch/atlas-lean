/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.Deterministic
public import MathlibExt.InformationTheory.Pinsker
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

open Protocol Real
private lemma fair_mass {X Y : Type*} (P : Protocol X Y) :
    ∑ t ∈ P.leaves, (1/2:ℝ)^t.length = 1 := by
  induction P with
  | output => simp [leaves]
  | alice _ l r hl hr | bob _ l r hl hr =>
    have dis : Disjoint (l.leaves.map ⟨List.cons false,List.cons_injective⟩)
        (r.leaves.map ⟨List.cons true,List.cons_injective⟩) := by
      apply disjoint_left.mpr; simp [Finset.mem_map]
    simp only [leaves,sum_union dis,sum_map,Function.Embedding.coeFn_mk,List.length_cons,pow_succ,
      ← sum_mul,hl,hr]; norm_num

/-- **The entropy deficit of a binary protocol measures bias in its terminal paths.**
Take a deterministic binary protocol on arbitrary input sets. On its finite set of leaves
let $p_t$ be nonnegative masses summing to one, and put $q_t=2^{-|t|}$, where $|t|$ is the
number of transmitted bits on path $t$. The $q_t$ sum to one, including leaves no input
reaches. Expected path length times $\ln 2$ minus entropy in nats equals
$\sum_t p_t\log(p_t/q_t)$, with a zero-mass term taken as zero. This excess is at least
one half of $(\sum_t|p_t-q_t|)^2$, and is zero precisely when every $p_t=q_t$.

Source: A. Rao and A. Yehudayoff, *Communication Complexity* (authors' public draft, ch. 6,
proof of Theorem 6.1, pp. 74–75; Lemma 6.6, p. 79) (not read; unverified), for the identity
expected length minus entropy equals the divergence from the fair-branch leaf weights
$2^{-\ell}$, and for Pinsker's inequality (in bits, with statistical distance). Derived here:
the leaf weights sum to exactly one over all leaves of a protocol tree, the nats/$\ell^1$ form
of the bound, and the equality case. -/
theorem transcript_kraft_deficit {X Y : Type*} (P : Protocol X Y) (p : P.leaves → ℝ)
    (non : ∀ t, 0 ≤ p t) (mass : ∑ t, p t = 1) :
    let q := fun t : P.leaves => (1/2:ℝ)^t.val.length
    let D := (∑ t, p t*t.val.length)*log 2 + ∑ t,p t*log (p t)
    (∑ t,q t)=1 ∧ D=(∑ t,p t*log (p t/q t)) ∧
      (∑ t,|p t-q t|)^2 ≤ 2*D ∧ (D=0 ↔ ∀ t,p t=q t) := by
  intro q D
  have qp t : 0 < q t := pow_pos (by norm_num) _
  have norm : ∑ t,q t=1 := (sum_coe_sort P.leaves _).trans (fair_mass P)
  have eq : D=∑ t,p t*log (p t/q t) := by
    dsimp only [D]; rw [sum_mul, ← sum_add_distrib]; apply sum_congr rfl; intro t _
    by_cases z : p t=0
    · simp [z]
    · rw [log_div z (qp t).ne']; simp [q,log_pow]; ring
  have bound := MathlibExt.InformationTheory.Pinsker.csiszar_kullback_pinsker_of_support p q
    non (fun t => (qp t).le) mass norm (fun t z => False.elim ((qp t).ne' z))
  rw [← eq] at bound
  refine ⟨norm,eq,bound,?_,?_⟩
  · intro zero t; have z : (∑ s,|p s-q s|)=0 := by nlinarith [sq_nonneg (∑ s,|p s-q s|)]
    have := (sum_eq_zero_iff_of_nonneg (s := univ) (fun s _ =>
      abs_nonneg (p s-q s))).mp z t (mem_univ _)
    exact sub_eq_zero.mp (abs_eq_zero.mp this)
  · intro h; rw [eq]; simp_rw [h,div_self (qp _).ne',log_one,mul_zero,sum_const_zero]

end MathlibExt.Computability.CommunicationComplexity
