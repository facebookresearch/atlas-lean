/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset Filter
open scoped BigOperators Topology

/-- **Triple majority sends a fair pair correlation $r$ to $(3r+r^3)/4$.**
Take three independent copies of a sign pair whose two marginals are fair. Their majorities
again have fair marginals, and the entire output pair law is determined by the new
correlation. Repeating the update from $|r|<1$ drives correlation to zero at least as fast
as the geometric factor $((3+r^2)/4)^d$; both endpoint correlations stay fixed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 2.6, p. 44, defines recursive majority by applying majority
to disjoint blocks at each depth. The exact signed-correlation update for three independent
unbiased sign pairs, its iteration and a geometric decorrelation estimate at any fixed interior
starting correlation are proved here. -/
theorem triple_majority_correlation_iteration (r : ℝ) (hr : |r| ≤ 1) :
    let P := fun (u : ℝ) (a b : Bool) => (1+u*cubeVal a*cubeVal b)/4
    let maj := fun a b c : Bool => if a=b then a else c
    let step := fun (Q : Bool → Bool → ℝ) (a b : Bool) =>
      ∑ i,∑ j,∑ k,∑ l,∑ m,∑ n : Bool,
        if maj i k m=a ∧ maj j l n=b then Q i j*Q k l*Q m n else 0
    let F := fun t : ℝ => (3*t+t^3)/4
    let seq := fun d : ℕ => F^[d] r
    (∀ a b,0≤P r a b) ∧ (∀ a,(∑ b,P r a b)=1/2 ∧ (∑ b,P r b a)=1/2) ∧
      (∀ d,(step^[d]) (P r)=P (seq d)) ∧
      (∀ d,|seq d| ≤ |r| * ((3+r^2)/4)^d) ∧
      (|r|<1 → Tendsto seq atTop (𝓝 0)) ∧ F 1=1 ∧ F (-1)= -1 := by
  intro P maj step F seq
  have calcLaw t : step (P t)=P (F t) := by
    funext a b; cases a <;> cases b <;> norm_num [step,P,F,maj,Fintype.sum_bool] <;> ring
  have next d : seq (d+1)=F (seq d) := Function.iterate_succ_apply' ..
  have law d : (step^[d]) (P r)=P (seq d) := by
    induction d with
    | zero => rfl
    | succ d ih => rw [Function.iterate_succ_apply',ih,calcLaw,next]
  let q := (3+r^2)/4
  have q0 : 0≤q := by dsimp [q]; positivity
  have sq := (sq_le_sq₀ (abs_nonneg r) zero_le_one).mpr hr; rw [sq_abs,one_pow] at sq
  have q1 : q ≤ 1 := by dsimp [q]; linarith only [sq]
  have bd d : |seq d| ≤ |r| * q^d := by
    induction d with
    | zero => simp [seq]
    | succ d ih =>
      have sm := ih.trans (mul_le_of_le_one_right (abs_nonneg r) (pow_le_one₀ q0 q1))
      have sq := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr sm; rw [sq_abs,sq_abs] at sq
      have e : seq (d+1)=seq d*((3+(seq d)^2)/4) := by rw [next]; dsimp only [F]; ring
      rw [e,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (3+(seq d)^2)/4),pow_succ q]
      have b : (3+(seq d)^2)/4 ≤ q := by dsimp [q]; linarith only [sq]
      calc _ ≤ (|r| * q^d)*q := mul_le_mul ih b (by positivity) (by positivity)
           _ = _ := by ring
  refine ⟨?_,?_,law,bd,?_,by norm_num [F],by norm_num [F]⟩
  · have h := abs_le.mp hr; intro a b
    cases a <;> cases b <;> dsimp [P,cubeVal] <;> linarith [h.1,h.2]
  · intro a; cases a <;> simp [P] <;> ring
  · intro lt; have l := (sq_lt_sq₀ (abs_nonneg r) zero_le_one).mpr lt; rw [sq_abs,one_pow] at l
    have qlt : q<1 := by dsimp [q]; linarith only [l]
    have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one q0 qlt).const_mul |r|
    exact squeeze_zero_norm bd (by simpa using lim)

end BooleanCube
