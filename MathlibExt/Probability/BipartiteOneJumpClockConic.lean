/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Bipartite single-jump calibration at two recording lengths

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transitions, p. 36. Vadhan describes a walk by stochastic transitions. This
experiment uses conditioned single-move records with the named starting row and observations in
both directions.
-/

@[expose] public section
namespace MathlibExt.Probability.BipartiteOneJumpClockConic

/-- **Agreement up to a positive scale at each starting row in both directions.**
For a complete bipartite jump graph, divide out its known positive jump factors.
Conditioning on a single move erases one normalizer per starting vertex. With
one stay the remaining weight is $x+y$; with two stays it is $x^2+xy+y^2$,
according to where the stays fall relative to the move. Reversing the starting
shore uses the same weights but independently normalized columns.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transitions, p. 36. Vadhan describes walks by their transitions. Conditioning two
lengths on exactly one jump and comparing both shores are defined here. -/
def same {I J : Type*} (f g : I → J → ℝ) :=
  (∀ i,∃ r>0,∀ j,g i j=r*f i j) ∧ ∀ j,∃ s>0,∀ i,g i j=s*f i j

private theorem align {I J : Type*} (b : J) (f g : I → J → ℝ)
    (nonzero : ∀ i j, f i j ≠ 0) (obs : same f g) : ∃ r>0,∀ i j,g i j=r*f i j := by
  obtain ⟨z,pz,col⟩ := obs.2 b; refine ⟨z,pz,?_⟩; intro i j
  obtain ⟨r,_,row⟩ := obs.1 i; have e := row b; rw [col] at e
  exact (mul_right_cancel₀ (nonzero i b) e) ▸ row j

/-- **The third clock reading eliminates the opposed shore shift.** Two lengths of
single-jump observations constrain a rival to one positive scale $k$ and an
opposed offset $t$. The quadratic reading supplies a common multiplier $l$ and
the displayed equation for every cross-edge. Two distinct clock levels on each
shore force $l=k^2$ by a rectangular difference and then $t=0$. A homogeneous
change of scale is invisible to both experiments.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transitions, p. 36. Vadhan uses stochastic walk steps. The conic obstruction and its
removal by heterogeneous clocks on opposite banks are derived here. -/
theorem identify {I J : Type*} (x X : I → ℝ) (y Y : J → ℝ) (a b : I) (c d : J)
    (px : ∀ i, 0 < x i) (py : ∀ j, 0 < y j) :
    let fits := fun (X : I → ℝ) (Y : J → ℝ) ↦
      same (fun i j ↦ x i+y j) (fun i j ↦ X i+Y j) ∧
      same (fun i j ↦ (x i)^2+x i*y j+(y j)^2) (fun i j ↦ (X i)^2+X i*Y j+(Y j)^2)
    (fits X Y ↔ ∃ k>0,∃ t l : ℝ,0<l ∧ (∀ i,X i=k*x i+t) ∧ (∀ j,Y j=k*y j-t) ∧
      ∀ i j,(l-k^2)*((x i)^2+x i*y j+(y j)^2)=t*(k*(x i-y j)+t)) ∧
      (x a≠x b → y c≠y d → (fits X Y ↔ ∃ k>0,(∀ i,X i=k*x i) ∧ ∀ j,Y j=k*y j)) := by
  intro fits; have scale {f g : I → J → ℝ} {s : ℝ} (pos : 0<s) (all : ∀ i j,g i j=s*f i j) :
      same f g := ⟨fun i ↦ ⟨s,pos,all i⟩,fun j ↦ ⟨s,pos,fun i ↦ all i j⟩⟩
  have first : fits X Y ↔ ∃ k>0,∃ t l : ℝ,0<l ∧ (∀ i,X i=k*x i+t) ∧ (∀ j,Y j=k*y j-t) ∧
      ∀ i j,(l-k^2)*((x i)^2+x i*y j+(y j)^2)=t*(k*(x i-y j)+t) := by
    constructor
    · rintro ⟨one,two⟩; obtain ⟨k,pk,h⟩ := align c _ _ (fun i j ↦ (add_pos (px i) (py j)).ne') one
      obtain ⟨l,pl,g⟩ := align c _ _
        (fun i j ↦ (add_pos_of_pos_of_nonneg
          (add_pos (sq_pos_of_pos (px i)) (mul_pos (px i) (py j)))
          (sq_nonneg (y j))).ne') two
      let t := X a-k*x a
      have R j : Y j=k*y j-t := by dsimp only [t]; linear_combination h a j
      have L i : X i=k*x i+t := by have e := h i c; rw [R] at e; linear_combination e
      refine ⟨k,pk,t,l,pl,L,R,?_⟩; intro i j; have e := g i j; rw [L,R] at e; linear_combination -e
    · rintro ⟨k,pk,t,l,pl,L,R,g⟩; refine ⟨scale pk ?_,scale pl ?_⟩ <;> intro i j <;> rw [L,R]
      · ring
      · linear_combination -(g i j)
  refine ⟨first,?_⟩; intro left right; constructor
  · intro obs; obtain ⟨k,pk,t,l,_,L,R,g⟩ := first.mp obs
    have sq : l=k^2 := by
      apply mul_right_cancel₀ (mul_ne_zero (sub_ne_zero.mpr left) (sub_ne_zero.mpr right))
      linear_combination g a c-g a d-g b c+g b d
    have zero : t=0 := by
      apply mul_right_cancel₀ (mul_ne_zero pk.ne' (sub_ne_zero.mpr left))
      have u := g a c; have v := g b c; rw [sq] at u v; linear_combination v-u
    exact ⟨k,pk,fun i ↦ by simpa only [zero,add_zero] using L i,fun j ↦ by
      simpa only [zero,sub_zero] using R j⟩
  · rintro ⟨k,pk,L,R⟩; apply first.mpr; refine ⟨k,pk,0,k^2,sq_pos_of_pos pk,?_,?_,?_⟩ <;> simp [L,R]

end MathlibExt.Probability.BipartiteOneJumpClockConic
