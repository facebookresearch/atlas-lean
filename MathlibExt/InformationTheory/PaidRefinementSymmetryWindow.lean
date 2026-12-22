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
open Set

/-- **An intermediate query price makes refining just one side strictly best.**
For a uniform target on the unit interval, make one threshold query and optionally make
a second within either resulting cell. Use posterior means and squared error, and pay
$k$ each time the second query is used. Parameterize $k=(3x^2+2x-1)/16$ by $1/3<x<1/2$.
The strategy leaving a cell of length $x$ alone and bisecting its complement beats every
strategy that always or never makes the second query, and uniquely minimizes cost among
single-refinement strategies up to reflection, precisely if $8x^3+4x^2>1$ and
$2x^3-2x^2-2x+1>0$. A cell of length $w$ contributes $w^3/12$ before query charges.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.18, p. 178, poses an estimation question for a uniform law.
Proved here: the strict asymmetric-tree design region for priced adaptive refinement.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem paid_refinement_symmetry_window (x : ℝ) (hx : x ∈ Ioo (1 / 3 : ℝ) (1 / 2)) :
    let k := (3*x^2+2*x-1)/16; let L := fun t : ℝ => t^3/12
    let N := fun t : ℝ => L t+L (1-t)
    let S := fun t u : ℝ => L t+L u+L (1-t-u)+k*(1-t)
    let B := fun t u v : ℝ => L u+L (t-u)+L v+L (1-t-v)+k
    let M := S x ((1-x)/2)
    (1<8*x^3+4*x^2 ∧ 0<2*x^3-2*x^2-2*x+1) ↔
      (∀ t∈Icc (0:ℝ) 1,M<N t) ∧
      (∀ t∈Icc (0:ℝ) 1,∀ u∈Icc (0:ℝ) t,∀ v∈Icc (0:ℝ) (1-t),M<B t u v) ∧
      ∀ t∈Icc (0:ℝ) 1,∀ u∈Icc (0:ℝ) (1-t),M≤S t u ∧ (S t u=M ↔ t=x ∧ u=(1-x)/2) := by
  intro k L N S B M
  have n t : N t-1/48=(t-1/2)^2/4 := by dsimp only [N,L]; ring
  have b t u v : B t u v-(1/192+k)=(t-1/2)^2/16+t*(u-t/2)^2/4+
      (1-t)*(v-(1-t)/2)^2/4 := by dsimp only [B,L]; ring
  have s t u : S t u-M=(t-x)^2*(t+2*x+1)/16+(1-t)*(u-(1-t)/2)^2/4 := by
    dsimp only [S,M,L,k]; ring
  have no : 1/48-M=(2*x^3-2*x^2-2*x+1)/16 := by dsimp only [M,S,L,k]; ring
  have both : 1/192+k-M=(8*x^3+4*x^2-1)/64 := by dsimp only [M,S,L,k]; ring
  constructor
  · rintro ⟨lo,hi⟩; refine ⟨?_,?_,?_⟩
    · intro t _; nlinarith only [no,n t,sq_nonneg (t-1/2),hi]
    · intro t ht u _ v _; nlinarith only [b t u v,both,lo,sq_nonneg (t-1/2),
        mul_nonneg ht.1 (sq_nonneg (u-t/2)),
        mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg (v-(1-t)/2))]
    · intro t ht u _; have pos : 0<t+2*x+1 := by linarith only [hx.1,ht.1]
      have l := mul_nonneg (sq_nonneg (t-x)) pos.le
      have h := mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg (u-(1-t)/2))
      refine ⟨by linarith only [s t u,l,h],?_,?_⟩
      · intro eq; have first : t=x := by
          by_contra ne
          nlinarith only [s t u,eq,h,mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) pos]
        subst t; refine ⟨rfl,?_⟩; by_contra ne
        nlinarith only [s x u,eq,mul_pos (by linarith only [hx.2] : 0<1-x)
          (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
      · rintro ⟨rfl,rfl⟩; rfl
  · rintro ⟨h₀,h₂,_⟩
    have l := h₀ (1/2) (by constructor <;> norm_num)
    have r := h₂ (1/2) (by constructor <;> norm_num) (1/4) (by constructor <;> norm_num)
      (1/4) (by constructor <;> norm_num)
    have e := n (1/2); have f := b (1/2) (1/4) (1/4)
    constructor <;> linarith only [no,both,l,r,e,f]

end InformationTheory
