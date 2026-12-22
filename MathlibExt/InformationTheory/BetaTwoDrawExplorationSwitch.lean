/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

namespace InformationTheory
open Set

/-- **A two-draw Bayesian design can strictly prefer the smaller first-step gain.**
Two independent Bernoulli sources have beta priors. The first has mean one half and total shape
three; the second has mean $p$ in $(0,1/16]$ and total shape one. Minimize the sum of the two
posterior variances after two draws; the second source choice can depend on the first response,
and a source can be chosen twice. The first source always offers the larger one-draw reduction.
Nevertheless there is exactly one switch point $z$ between $1/32$ and $1/24$: starting with the
second source gives greater expected reduction precisely above $z$, and ties only at $z$. The
switch solves $p(1-p)/4+p((1-p^2)/36-1/64)=3/320$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §32.1.1, Lemma 32.3, p. 606, considers gains from repeated observations.
Proved here: the exact adaptive reversal under posterior squared-error risk for two beta priors.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem beta_two_draw_exploration_switch :
    let gain:=fun m s : ℝ => m*(1-m)/(s+1)^2
    let first:=fun m s v : ℝ => gain m s+
      m*max v (gain ((s*m+1)/(s+1)) (s+1))+(1-m)*max v (gain (s*m/(s+1)) (s+1))
    let A:=fun p => first (1/2) 3 (gain p 1); let B:=fun p => first p 1 (gain (1/2) 3)
    let F:=fun p : ℝ => p*(1-p)/4+p*((1-p^2)/36-1/64)
    ∃ z∈Ioo (1/32:ℝ) (1/24),F z=3/320 ∧ ∀ p∈Ioc (0:ℝ) (1/16),
      gain p 1<gain (1/2) 3 ∧ (F p=3/320 ↔ p=z) ∧ (A p<B p ↔ z<p) ∧ (A p=B p ↔ p=z) := by
  intro gain first A B F
  have inc : StrictMonoOn F (Icc (0:ℝ) (1/16)) := by
    intro x hx y hy lt; have v : x^2+x*y+y^2≤3/256 := by
      nlinarith only [mul_le_mul hx.2 hx.2 hx.1 (by norm_num),
        mul_le_mul hx.2 hy.2 hy.1 (by norm_num),
        mul_le_mul hy.2 hy.2 hy.1 (by norm_num)]
    have h:=mul_pos (sub_pos.mpr lt) (show 0<(1-x-y)/4+1/36-1/64-(x^2+x*y+y^2)/36 by
      linarith only [hx.2,hy.2,v]); dsimp only [F]; nlinarith only [h]
  have cont : Continuous F := by dsimp only [F]; fun_prop
  have low : F (1/32)<3/320 := by norm_num [F]
  have high : 3/320<F (1/24) := by norm_num [F]
  obtain ⟨z,hz,root⟩:=intermediate_value_Icc (by norm_num : (1/32:ℝ)≤1/24) cont.continuousOn
    (show (3/320:ℝ)∈Icc (F (1/32)) (F (1/24)) from ⟨low.le,high.le⟩)
  have hin : z∈Ioo (1/32:ℝ) (1/24) := ⟨lt_of_le_of_ne hz.1 (by rintro rfl; linarith),
    lt_of_le_of_ne hz.2 (by rintro rfl; linarith)⟩
  have zz : z∈Icc (0:ℝ) (1/16) := ⟨by linarith [hz.1],by linarith [hz.2]⟩
  refine ⟨z,hin,root,?_⟩; intro p hp; have pp : p∈Icc (0:ℝ) (1/16) := ⟨hp.1.le,hp.2⟩
  have g : gain p 1<1/64 := by dsimp only [gain]; nlinarith only [hp.2,sq_pos_of_pos hp.1]
  have ga : gain (1/2) 3=1/64 := by norm_num [gain]
  have win : gain (1/2) 3<gain ((p+1)/2) 2 := by
    dsimp only [gain]; nlinarith only [mul_le_mul hp.2 hp.2 hp.1.le (by norm_num)]
  have loss : gain (p/2) 2≤gain (1/2) 3 := by dsimp only [gain]; nlinarith only [hp.2,sq_nonneg p]
  have a : A p=1/64+max (gain p 1) (3/320) := by dsimp [A,first]; norm_num [gain]; ring
  have b : B p=1/64+F p := by
    dsimp only [B,first]
    norm_num only [one_mul,one_add_one_eq_two]; rw [←ga,max_eq_right win.le,max_eq_left loss]
    dsimp only [gain,F]; ring
  have lift : gain p 1<F p := by
    have e:=mul_pos hp.1 (sub_pos.mpr win); dsimp only [gain,F] at *; nlinarith only [e]
  have eq : F p=3/320 ↔ p=z := by rw [←root]; exact inc.eq_iff_eq pp zz
  have gt : 3/320<F p ↔ z<p := by rw [←root]; exact inc.lt_iff_lt zz pp
  rw [a,b,ga]; refine ⟨g,eq,?_,?_⟩
  · rw [add_lt_add_iff_left,max_lt_iff]; tauto
  · rw [add_right_inj,←eq]; rcases le_total (gain p 1) (3/320) with h|h
    · rw [max_eq_right h]; exact eq_comm
    · rw [max_eq_left h]; constructor <;> intro e <;> linarith

end InformationTheory
