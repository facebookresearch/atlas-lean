/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Orbit majority minimizes binary-label disagreement under a finite group action.**
Let a finite group $G$ act on a finite set $X$, let $f$ be a binary labeling of $X$, and let
$p(x)$ be the average over $g \in G$ of the indicator that $f(g \cdot x)$ is true. All outer
averages are uniform averages over $X$. Rounding $p$ to a bit at $1/2$ gives an invariant
labeling whose average mismatch with $f$ is $m = \mathbb E\min(p,1-p)$, and every invariant
labeling has average mismatch at least $m$. The average over $x$ and $g$ of the indicator that
$f(g \cdot x) \ne f(x)$ equals $\mathbb E[2p(1-p)]$ and lies between $m$ and $2m$. For
nonempty $X$, these averages are probabilities when the input and the group element are sampled
independently and uniformly; for empty $X$, the outer averages are zero by convention.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.30, p. 39, introduces coordinate permutations and
automorphisms of cube tables. The optimal invariant binary-label approximation and its relation
to disagreement after random relabeling are proved here for arbitrary finite group actions. -/
theorem invariant_binary_orbit_fit {G X : Type*} [Group G] [Fintype G] [Fintype X]
    [MulAction G X] (f : X → Bool) :
    let p := fun x => 𝔼 g : G, if f (g • x) then (1:ℝ) else 0
    let best := fun x => decide (1/2 ≤ p x)
    let risk := fun h : X → Bool => 𝔼 x, if f x=h x then (0:ℝ) else 1
    let inv := fun h : X → Bool => ∀ (g : G) x,h (g • x)=h x
    let D := 𝔼 x, 𝔼 g : G, if f (g • x)=f x then (0:ℝ) else 1
    let m := 𝔼 x,min (p x) (1-p x)
    inv best ∧ risk best=m ∧ (∀ h, inv h → m ≤ risk h) ∧
      D=(𝔼 x,2*p x*(1-p x)) ∧ m ≤ D ∧ D ≤ 2*m := by
  classical
  intro p best risk inv D m
  let tag (b : Bool) : ℝ := if b then 1 else 0
  have pinv (g : G) x : p (g • x)=p x := by
    dsimp only [p]; exact Fintype.expect_equiv (Equiv.mulRight g) _ _ (fun k => by simp [mul_smul])
  have limits x : p x ∈ Set.Icc (0:ℝ) 1 := by
    dsimp [p]; constructor
    · apply expect_nonneg; intro g _; split_ifs <;> norm_num
    · calc _ ≤ 𝔼 _ : G,(1:ℝ) := by apply expect_le_expect; intro g _; split_ifs <;> norm_num
           _ = _ := Fintype.expect_const _
  have avg (v : X → ℝ) : (𝔼 x,𝔼 g : G,v (g • x))=𝔼 x,v x := by
    rw [expect_comm]; have e (g : G) : (𝔼 x,v (g • x))=𝔼 x,v x :=
      Fintype.expect_equiv (MulAction.toPerm g) _ _ (fun x => rfl)
    simp_rw [e]; simp
  let localRisk := fun (x : X) (b : Bool) => if b then 1-p x else p x
  have localEq x b : (𝔼 g : G,if f (g • x)=b then (0:ℝ) else 1)=localRisk x b := by
    cases b
    · apply expect_congr rfl; intro g _; cases f (g • x) <;> simp
    · have e (g : G) : (if f (g • x)=true then (0:ℝ) else 1)=1-tag (f (g • x)) := by
        cases f (g • x) <;> simp [tag]
      simp_rw [e,expect_sub_distrib]; simp [localRisk,p,tag]
  have rform h (hi : inv h) : risk h=𝔼 x,localRisk x (h x) := by
    dsimp only [risk]; rw [←avg (fun x => if f x=h x then (0:ℝ) else 1)]
    apply expect_congr rfl; intro x _
    rw [←localEq x (h x)]; apply expect_congr rfl; intro g _; rw [hi g x]
  have bh : inv best := by intro g x; simp [best,pinv]
  have choose x : localRisk x (best x)=min (p x) (1-p x) := by
    dsimp [localRisk,best]; by_cases h : 1/2 ≤ p x <;> simp [min_def] <;> split_ifs <;> linarith
  have quadratic : D=𝔼 x,2*p x*(1-p x) := by
    dsimp only [D]; simp_rw [localEq]; rw [←avg (fun x => localRisk x (f x))]
    apply expect_congr rfl; intro x _
    have e (g : G) : localRisk (g • x) (f (g • x))=p x+(1-2*p x)*tag (f (g • x)) := by
      dsimp [localRisk]; rw [pinv]; cases f (g • x) <;> simp [tag]; ring
    simp_rw [e,expect_add_distrib,←mul_expect]; change (𝔼 _ : G,p x)+(1-2*p x)*p x=_
    rw [Fintype.expect_const]; ring
  refine ⟨bh,by rw [rform best bh]; simp_rw [choose]; rfl,?_,quadratic,?_,?_⟩
  · intro h hi; rw [rform h hi]; apply expect_le_expect; intro x _; cases h x <;> simp [localRisk]
  · rw [quadratic]; apply expect_le_expect; intro x _
    have h := limits x
    rcases le_total (p x) (1-p x) with lo|lo
    · rw [min_eq_left lo]; nlinarith only [mul_nonneg h.1 (sub_nonneg.mpr lo)]
    · rw [min_eq_right lo]; nlinarith only [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr lo)]
  · rw [quadratic]; dsimp [m]; rw [mul_expect]; apply expect_le_expect; intro x _
    have h := limits x
    rcases le_total (p x) (1-p x) with lo|lo
    · rw [min_eq_left lo]; nlinarith only [sq_nonneg (p x)]
    · rw [min_eq_right lo]; nlinarith only [sq_nonneg (1-p x)]

end MathlibExt.Probability
