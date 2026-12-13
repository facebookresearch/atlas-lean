/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

/-- **Distinguishing low-influence truth tables by two queries.** For a positive number $n$
of input bits, choose a uniform cube point and an independent uniform bit position. Accept
if the two answers across that edge differ. For a fixed oracle the acceptance probability is
its total influence divided by $n$; for a uniform random oracle it is $1/2$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §4.5, application following Corollary 4.32, p. 107.
The calculation does not assert a circuit-size or running-time bound. -/
theorem edge_test_influence {n : ℕ} (hn : 0 < n) :
    let rate := fun (f : BoolCube n → Bool) => 𝔼 i : Fin n, 𝔼 x,
      if f (flipCoord x i) ≠ f x then (1:ℝ) else 0
    (∀ f, rate f = boolTotalInfluence (fun x => cubeVal (f x)) / n) ∧
      (𝔼 f : (BoolCube n → Bool), rate f) = 1/2 := by
  classical
  intro rate
  have : NeZero n := ⟨hn.ne'⟩
  constructor
  · intro f
    have sg x : cubeVal (f x) = 1 ∨ cubeVal (f x) = -1 := by cases f x <;> simp
    have inj : Function.Injective cubeVal := by
      intro a b h; cases a <;> cases b <;> first | rfl | norm_num at h
    simp only [rate,Fintype.expect_eq_sum_div_card,boolTotalInfluence,
      boolInfluence_eq_expect_ite_ne sg,inj.ne_iff,Fintype.card_fin]
  · have fair (i : Fin n) (x : BoolCube n) :
        (𝔼 f : (BoolCube n → Bool), if f (flipCoord x i) ≠ f x then (1:ℝ) else 0) = 1/2 := by
      let y := flipCoord x i
      have ne : x ≠ y := by
        intro e; have h := congrFun e i; change x i = flipCoord x i i at h
        cases a : x i <;> simp [a] at h
      let flip (f : BoolCube n → Bool) := Function.update f y (!(f y))
      have inv f : flip (flip f) = f := by funext z; by_cases a : z = y <;> simp [flip,a]
      let E : (BoolCube n → Bool) ≃ (BoolCube n → Bool) := ⟨flip,flip,inv,inv⟩
      let Z (f : BoolCube n → Bool) : ℝ := if f y ≠ f x then 1 else 0
      have togg (f : BoolCube n → Bool) : Z (E f) = 1-Z f := by
        change Z (flip f) = _
        cases b : f y <;> cases c : f x <;> norm_num [Z,flip,ne,b,c]
      have same := Fintype.expect_equiv E Z (fun f => 1-Z f) (fun f => by
        rw [togg]; ring)
      rw [expect_sub_distrib,Fintype.expect_const] at same
      change (𝔼 f, Z f) = _; linarith
    let Q (f : BoolCube n → Bool) (i : Fin n) (x : BoolCube n) : ℝ :=
      if f (flipCoord x i) ≠ f x then 1 else 0
    calc (𝔼 f, 𝔼 i, 𝔼 x, Q f i x) = 𝔼 i, 𝔼 f, 𝔼 x, Q f i x := expect_comm ..
         _ = 𝔼 i, 𝔼 x, 𝔼 f, Q f i x := expect_congr rfl fun _ _ => expect_comm ..
         _ = _ := by simp only [Q,fair,Fintype.expect_const]

end BooleanCube
