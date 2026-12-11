/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

private lemma bit_error (u v : ℝ) (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) (guess : Bool) :
    (1-u)*(1-v)*(1/4-|u-1/2|-|v-1/2|) ≤ (if guess then 1-u*v else u*v) := by
  let e := if guess then 1-u*v else u*v
  have diff : |u*v-1/4| ≤ |u-1/2| + |v-1/2| := by
    rw [show u*v-1/4 = (u-1/2)*v+(1/2)*(v-1/2) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hv.1,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    nlinarith [mul_nonneg (abs_nonneg (u-1/2)) (sub_nonneg.mpr hv.2),abs_nonneg (v-1/2)]
  have uv := mul_le_mul hu.2 hv.2 hv.1 zero_le_one
  have nn : 0 ≤ e := by cases guess <;> dsimp [e] <;> nlinarith [mul_nonneg hu.1 hv.1]
  have low : 1/4 - |u-1/2| - |v-1/2| ≤ e := by
    rcases abs_le.mp diff with ⟨l,r⟩; cases guess <;> dsimp [e] <;> linarith
  have weight : (1-u)*(1-v) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (by linarith [hu.2]) (by linarith [hv.2]),
    (mul_le_mul (show 1-u ≤ 1 by linarith [hu.1]) (show 1-v ≤ 1 by linarith [hv.1])
      (by linarith [hv.2]) zero_le_one).trans_eq (by ring)⟩
  exact (mul_le_mul_of_nonneg_left low weight.1).trans (by
    simpa using mul_le_mul_of_nonneg_right weight.2 nn)

/-- **Accurate planted-intersection transcripts force conditional bias.**
A finite transcript space has nonnegative real probabilities adding to one. Two marked
bits are independent conditional on each transcript, with respective probabilities $u,v$
of being one. Before seeing the transcript they are independent fair bits: the averages
of $u,v,uv$ are $1/2,1/2,1/4$. Predict whether both are one from the transcript alone.
If the error probability is at most $1/32$, then in at least one direction the expected
posterior bias of a bit, conditional on the other bit being zero, is at least $1/32$.
Bias here is absolute deviation of its posterior one-probability from $1/2$.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 6, proof of Theorem 6.13 after Claim 6.14, p. 86,
equation (6.2).
This is the two-bit estimation step under the product-posterior hypothesis, not the
communication lower bound for the entire disjointness problem. -/
theorem planted_intersection_posterior {T : Type*} [Fintype T] (w u v : T → ℝ)
    (hw : ∀ t, 0 ≤ w t) (norm : ∑ t, w t = 1)
    (hu : ∀ t, u t ∈ Set.Icc 0 1) (hv : ∀ t, v t ∈ Set.Icc 0 1)
    (ua : ∑ t, w t * u t = 1 / 2) (va : ∑ t, w t * v t = 1 / 2)
    (uv : ∑ t, w t * (u t * v t) = 1 / 4) (guess : T → Bool)
    (err : (∑ t, w t * (if guess t then 1 - u t * v t else u t * v t)) ≤ 1 / 32) :
    1 / 32 ≤ 2*(∑ t, w t*(1-v t)*|u t-1 / 2|) ∨ 1 / 32 ≤ 2*(∑ t, w t*(1-u t)*|v t-1 / 2|) := by
  let z t := w t * ((1-u t)*(1-v t))
  have zz : ∑ t, z t = 1/4 := by
    have eq t : z t = w t - w t*u t - w t*v t + w t*(u t*v t) := by dsimp [z]; ring
    simp only [eq,sum_add_distrib,sum_sub_distrib,norm,ua,va,uv]; norm_num
  have le := sum_le_sum (s := univ) fun t _ =>
    mul_le_mul_of_nonneg_left (bit_error _ _ (hu t) (hv t) (guess t)) (hw t)
  have eq t : w t*((1-u t)*(1-v t)*(1/4-|u t-1/2|-|v t-1/2|)) =
      z t*(1/4)-z t*|u t-1/2|-z t*|v t-1/2| := by dsimp [z]; ring
  simp only [eq,sum_sub_distrib, ← sum_mul,zz] at le
  have a t : z t*|u t-1/2| ≤ w t*(1-v t)*|u t-1/2| := by
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _); dsimp [z]
    nlinarith [mul_nonneg (hw t) (mul_nonneg (hu t).1 (sub_nonneg.mpr (hv t).2))]
  have b t : z t*|v t-1/2| ≤ w t*(1-u t)*|v t-1/2| := by
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _); dsimp [z]
    nlinarith [mul_nonneg (hw t) (mul_nonneg (hv t).1 (sub_nonneg.mpr (hu t).2))]
  by_contra! bad
  linarith [sum_le_sum (s := univ) (fun t _ => a t),sum_le_sum (s := univ) (fun t _ => b t)]

end MathlibExt.Computability.CommunicationComplexity
