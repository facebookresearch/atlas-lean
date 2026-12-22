/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace InformationTheory
open MeasureTheory

/-- **Three fragment moments detect the only scale ambiguity of an unmarked uniform break.**
Cut a stick of unknown length $L>0$ uniformly along its length. Retain the longer piece
with probability $p\in[0,1]$, independently of the cut, otherwise the shorter. If two
experiments give the same first three raw moments for the retained length, their lengths
and retention probabilities agree, with just one exception up to exchange: an unbiased
choice on one stick and a shorter-only choice on a stick twice as long. Both choices then
produce a uniform length on the whole shorter stick, so no higher moment separates them.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.18, p. 178, asks about sufficiency for a uniform endpoint.
Proved here: the exact three-moment ambiguity of selectively retained fragments.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem unlabelled_fragment_moment_doubling (s t p q : ℝ) (sp : 0 < s) (tp : 0 < t) :
    let M := fun (l a : ℝ) (j : ℕ) => l^j*2*((1-a)*(∫ u in (0:ℝ)..(1/2),u^j)+
      a*(∫ u in (1/2:ℝ)..1,u^j))
    (M s p 1=M t q 1 ∧ M s p 2=M t q 2 ∧ M s p 3=M t q 3) ↔
      (s=t ∧ p=q) ∨ (t=2*s ∧ p=1/2 ∧ q=0) ∨ (s=2*t ∧ p=0 ∧ q=1/2) := by
  intro M
  have one l a : M l a 1=l*(1/4+a/2) := by
    dsimp only [M]; rw [integral_pow,integral_pow]; norm_num; ring
  have two l a : M l a 2=l^2*(1/12+a/2) := by
    dsimp only [M]; rw [integral_pow,integral_pow]; norm_num; ring
  have three l a : M l a 3=l^3*(1/32+7*a/16) := by
    dsimp only [M]; rw [integral_pow,integral_pow]; norm_num; ring
  rw [one,one,two,two,three,three]; constructor
  · rintro ⟨m,v,h⟩; let k := s*(1/4+p/2)
    have f : s*p=2*k-s/2 := by dsimp only [k]; ring
    have g : t*q=2*k-t/2 := by dsimp only [k]; linarith only [m]
    have e : (s-t)*(6*k-s-t)=0 := by linear_combination 6*v-3*s*f+3*t*g
    rcases mul_eq_zero.mp e with st|sum
    · have eq := sub_eq_zero.mp st; subst t; left; refine ⟨rfl,?_⟩
      have z := mul_left_cancel₀ sp.ne' m; linarith only [z]
    have j : (s-t)*(s-2*t)*(2*s-t)=0 := by
      linear_combination -48*h+21*s^2*f-21*t^2*g+(7*(s^2-t^2))*sum
    rcases mul_eq_zero.mp j with z|z
    · rcases mul_eq_zero.mp z with z|z
      · have eq := sub_eq_zero.mp z; subst t; left; refine ⟨rfl,?_⟩
        have z := mul_left_cancel₀ sp.ne' m; linarith only [z]
      · right; right; have st : s=2*t := sub_eq_zero.mp z
        refine ⟨st,by apply (mul_left_cancel₀ sp.ne'); linarith only [f,sum,st],?_⟩
        apply (mul_left_cancel₀ tp.ne'); linarith only [g,sum,st]
    · right; left; have st : t=2*s := (sub_eq_zero.mp z).symm
      refine ⟨st,?_,by apply (mul_left_cancel₀ tp.ne'); linarith only [g,sum,st]⟩
      apply (mul_left_cancel₀ sp.ne'); linarith only [f,sum,st]
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;> refine ⟨?_,?_,?_⟩ <;> ring

end InformationTheory
