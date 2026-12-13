/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **Lag three and fourfold unanimity resolve a second-order binary flow except at balance.**
Consider a stationary binary chain of memory two with positive pair masses $u,v,v,w$ for
$00,01,10,11$. Write $x$ and $l-x$ for the masses of $101$ and $111$, respectively, so
$l$ is the joint one probability at lag two. Assume $0<x<v$ and $0<l-x<w$. At the same
pair masses and $l$, compare possible triple tables via two readings: the probability of
ones at both ends of a length-four block and the probability that all four bits agree.
Equality of the two readings forces the same table, except when $u=w$; at balance the
only other fit is the symbol-complement table, with $101$ mass $v+l-u-x$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.31, p. 181, poses a question on a stationary finite chain.
Proved here: the two-readout identification criterion for the indicated binary memory model.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem unanimity_memory_orientation (u v w l x y : ℝ) (up : 0 < u) (vp : 0 < v)
    (wp : 0 < w) (regular : x < v ∧ l - x < w) :
    let F := fun z : ℝ => (v-z)^2/u+2*z*(w-l+z)/v+(l-z)^2/w
    let G := fun z : ℝ => (u-v+z)^2/u+(l-z)^2/w
    (F x=F y ∧ G x=G y) ↔ x=y ∨ (u=w ∧ x+y=v+l-u) := by
  intro F G; have h : 0<w+v-l := by linarith only [regular.1,regular.2]
  constructor
  · rintro ⟨f,g⟩; by_cases eq : x=y
    · exact Or.inl eq
    right; let t := x+y
    have a : (w*v+2*u*w+u*v)*t-2*v^2*w+2*u*w*(w-l)-2*u*v*l=0 := by
      apply (mul_left_cancel₀ (sub_ne_zero.mpr eq)); rw [mul_zero]
      dsimp only [F] at f; dsimp only [t]; field_simp at f; linear_combination f
    have b : (w+u)*t+2*w*(u-v)-2*u*l=0 := by
      apply (mul_left_cancel₀ (sub_ne_zero.mpr eq)); rw [mul_zero]
      dsimp only [G] at g; dsimp only [t]; field_simp at g; linear_combination g
    have c : (w-u)*(w+v-l)=0 := by
      apply (mul_left_cancel₀ (mul_pos (mul_pos (by norm_num : 0<(2:ℝ)) up) wp).ne')
      rw [mul_zero]; linear_combination (w+u)*a-(w*v+2*u*w+u*v)*b
    have uw := sub_eq_zero.mp ((mul_eq_zero.mp c).resolve_right h.ne'); subst w
    refine ⟨rfl,?_⟩; apply (mul_left_cancel₀ (mul_pos (by norm_num : 0<(2:ℝ)) up).ne')
    dsimp only [t] at b; linear_combination b
  · rintro (rfl|⟨rfl,sum⟩)
    · exact ⟨rfl,rfl⟩
    · have e : y=v+l-u-x := by linarith only [sum]
      rw [e]; dsimp only [F,G]; constructor <;> field_simp <;> ring

end InformationTheory
