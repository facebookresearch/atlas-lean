/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.BrouwerFixedPoint
import Mathlib.Algebra.BigOperators.Field

/-!
# An interior zero of a field on a product of simplices

Normalize the positive part of one Euler step separately in each simplex. At a Brouwer fixed
point no coordinate can vanish, so truncation is inactive and the zero-sum condition makes each
normalizing factor one. This does not require a differentiable field or a flow.
-/

@[expose] public section

open Convexity
open MathlibExt.Topology.BrouwerFixedPoint

namespace Convexity.StdSimplex

/-- Let `v` be a field on a finite product of simplices on finite nonempty sets. Suppose each
coordinate is continuous, the coordinates of `v` in each factor sum to zero at every profile,
and each zero weight has strictly positive field coordinate. Then `v` vanishes at some profile
whose weights are all strictly positive.

Sources: Derived here from Brouwer's fixed-point theorem, generalizing the inward-field argument
of Bauer, Broom and Alonso, arXiv:1905.07839v2, Lemma 3.3. -/
theorem exists_interior_zero_of_inward {ι : Type*} [Finite ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    (v : (∀ i, StdSimplex ℝ (S i)) → ∀ i, S i → ℝ)
    (hv : ∀ i h, Continuous fun x => v x i h) (hs : ∀ x i, ∑ h, v x i h = 0)
    (hin : ∀ x i h, (x i).weights h = 0 → 0 < v x i h) :
    ∃ x, (∀ i h, 0 < (x i).weights h) ∧ ∀ i h, v x i h = 0 := by
  classical
  let w (x : ∀ i, StdSimplex ℝ (S i)) (i : ι) (h : S i) :=
    max ((x i).weights h + v x i h) 0
  let z (x : ∀ i, StdSimplex ℝ (S i)) (i : ι) := ∑ h, w x i h
  have hz (x i) : 0 < z x i := by
    have hle : ∑ h, ((x i).weights h + v x i h) ≤ z x i :=
      Finset.sum_le_sum fun h _ => le_max_left _ _
    rw [Finset.sum_add_distrib, (x i).total_of_fintype, hs, add_zero] at hle
    exact zero_lt_one.trans_le hle
  let g (x : ∀ i, StdSimplex ℝ (S i)) (i : ι) : StdSimplex ℝ (S i) :=
    ofFun (fun h => w x i h / z x i) (fun _ => div_nonneg (le_max_right _ _) (hz x i).le)
      (by rw [← Finset.sum_div]; exact div_self (hz x i).ne')
  have hw (i) (h : S i) : Continuous fun x => w x i h :=
    (((continuous_weights_apply ℝ h).comp (continuous_apply i)).add (hv i h)).max continuous_const
  have hg : Continuous g := by
    apply continuous_pi
    intro i
    apply continuous_of_continuous_weights
    intro h
    simp only [g, ofFun_weights]
    have hzcont : Continuous fun x => z x i := continuous_finsetSum _ fun k _ => hw i k
    exact (hw i h).div hzcont (fun x => (hz x i).ne')
  obtain ⟨x, hx⟩ := exists_fixedPoint_pi g hg
  have heq (i) (h : S i) : w x i h / z x i = (x i).weights h := by
    simpa only [g, ofFun_weights] using congrArg (fun y => (y i).weights h) hx
  have hpos (i) (h : S i) : 0 < (x i).weights h := by
    by_contra! hn
    have he := le_antisymm hn ((x i).weights_nonneg h)
    have hp : 0 < w x i h := lt_max_of_lt_left (by simpa [he] using hin x i h he)
    exact (ne_of_gt (div_pos hp (hz x i))) ((heq i h).trans he)
  have hw' (i) (h : S i) : w x i h = (x i).weights h + v x i h := by
    have ha := (div_eq_iff (hz x i).ne').mp (heq i h)
    have hb : 0 < w x i h := ha ▸ mul_pos (hpos i h) (hz x i)
    exact max_eq_left (le_of_lt (lt_of_not_ge fun hn => by
      simp [w, max_eq_right hn] at hb))
  have hz' (i) : z x i = 1 := by
    simp only [z, hw', Finset.sum_add_distrib, (x i).total_of_fintype, hs, add_zero]
  refine ⟨x, hpos, fun i h => ?_⟩
  have he := heq i h
  rw [hz', div_one, hw'] at he
  linarith

end Convexity.StdSimplex
