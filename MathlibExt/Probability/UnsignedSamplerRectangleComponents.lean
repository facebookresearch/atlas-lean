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
# Unsigned crossed-pair differences for sampling tables

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan estimates finite oracle averages. These squared
differences between two pairings and the graph-dependent ambiguity are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.UnsignedSamplerRectangleComponents

/-- **Squared change between the matched and crossed pairing of two sampler rows.**
The inputs are a real table, two row indices and two column indices. Any additive
row or column effect cancels; squaring models a register without an orientation.
Repeated indices give a zero contrast.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan formulates sampling through bounded oracle
averages. The matched-versus-crossed unsigned comparison is defined here. -/
def rect {I J : Type*} (f : I → J → ℝ) (a b : I) (j k : J) :=
  (f a j-f b j-f a k+f b k)^2

private theorem oneColumn {I : Type*} (x y : I → ℝ) (o : I) (z : x o = 0 ∧ y o = 0)
    (h : ∀ i j, (x i - x j) ^ 2 = (y i - y j) ^ 2) :
    ∃ s : ℝ, s ^ 2 = 1 ∧ ∀ i, y i = s * x i := by
  have sq i : (x i)^2=(y i)^2 := by simpa [z] using h i o
  by_cases empty : ∀ i,x i=0
  · exact ⟨1,by norm_num,fun i ↦ by have t := sq i; rw [empty i] at t ⊢; nlinarith⟩
  · push Not at empty; obtain ⟨a,live⟩ := empty
    obtain ⟨s,unit,axis⟩ : ∃ s : ℝ,s^2=1 ∧ y a=s*x a := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sq a) with e|e
      · exact ⟨1,by norm_num,by linarith⟩
      · exact ⟨-1,by norm_num,by linarith⟩
    refine ⟨s,unit,?_⟩; intro i
    have prod : (x i)*(x a)=(y i)*(y a) := by linear_combination ((sq i)+(sq a)-h i a)/2
    rw [axis] at prod; apply mul_right_cancel₀ live
    linear_combination -s*prod-(y i*x a)*unit

private theorem separate {I : Type*} (x y : I → ℝ) (o : I) (z : x o = 0 ∧ y o = 0)
    (hx : ∃ i, x i ≠ 0) (hy : ∃ i, y i ≠ 0) :
    ∃ i j, x i - x j ≠ 0 ∧ y i - y j ≠ 0 := by
  obtain ⟨a,ha⟩ := hx; obtain ⟨b,hb⟩ := hy
  by_cases e : y a=0
  · by_cases h : x b=0
    · exact ⟨a,b,by simpa [h] using ha,by simpa [e] using hb⟩
    · exact ⟨b,o,by simpa [z] using h,by simpa [z] using hb⟩
  · exact ⟨a,o,by simpa [z] using ha,by simpa [z] using e⟩

/-- **Signs align exactly along queried edges with two active centered columns.**
All row pairs may be queried with the anchor column and any other column, and
also with the specified additional column pairs. Subtract the anchor row and
column effects. A centered column is active if it is nonzero somewhere. Equal
unsigned readings are equivalent to multiplying each centered column by a sign,
with the signs required to agree across each queried pair of active columns.
Thus signs on disconnected active components are independent, even when columns
within a component have disjoint nonzero supports in the centered table.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan's oracle sampling model motivates comparing
pairings of entries. The sparse column-graph classification for unsigned rectangle data is
derived here. -/
theorem fibers {I J : Type*} (f g : I → J → ℝ) (o : I) (r : J) (E : J → J → Prop) :
    let C := fun (v : I → J → ℝ) i j ↦ v i j-v o j-v i r+v o r
    let active := fun j ↦ ∃ i,C f i j≠0
    ((∀ a b j,rect f a b j r=rect g a b j r) ∧
      (∀ a b j k,E j k → rect f a b j k=rect g a b j k)) ↔
      ∃ s : J → ℝ,(∀ j,(s j)^2=1) ∧ (∀ i j,C g i j=s j*C f i j) ∧
        ∀ j k,E j k → active j → active k → s j=s k := by
  intro C active
  let D := fun (v : I → J → ℝ) a b j ↦ C v a j-C v b j
  have rr v a b j k : rect v a b j k=(D v a b j-D v a b k)^2 := by dsimp [rect,D,C]; ring
  have anchor v a b : D v a b r=0 := by dsimp [D,C]; ring
  constructor
  · rintro ⟨base,edge⟩
    have col j := oneColumn (fun i ↦ C f i j) (fun i ↦ C g i j) o
      (by dsimp [C]; constructor <;> ring)
      (by intro a b; simpa only [rr,anchor,sub_zero,D] using base a b j)
    choose s unit form using col
    have scale a b j : D g a b j=s j*D f a b j := by dsimp only [D]; rw [form,form]; ring
    refine ⟨s,unit,fun i j ↦ form j i,?_⟩; intro j k e l h
    obtain ⟨a,b,n,m⟩ := separate (fun i ↦ C f i j) (fun i ↦ C f i k) o
      (by dsimp [C]; constructor <;> ring) l h
    change D f a b j≠0 at n; change D f a b k≠0 at m
    have z := edge a b j k e; rw [rr,rr,scale,scale] at z
    have prod : s j*s k=1 := by
      apply mul_right_cancel₀ (mul_ne_zero n m)
      linear_combination (z+(D f a b j)^2*(unit j)+(D f a b k)^2*(unit k))/2
    linear_combination s k*prod-s j*(unit k)
  · rintro ⟨s,unit,h,links⟩
    have scale a b j : D g a b j=s j*D f a b j := by dsimp only [D]; rw [h,h]; ring
    constructor
    · intro a b j; simp only [rr,anchor,sub_zero,scale,mul_pow,unit,one_mul]
    · intro a b j k e; rw [rr,rr,scale,scale]; by_cases l : active j
      · by_cases m : active k
        · rw [links j k e l m,←mul_sub,mul_pow,unit,one_mul]
        · change ¬∃ i,C f i k≠0 at m; push Not at m
          have t : D f a b k=0 := by dsimp only [D]; rw [m,m,sub_self]
          simp [t,mul_pow,unit]
      · change ¬∃ i,C f i j≠0 at l; push Not at l
        have t : D f a b j=0 := by dsimp only [D]; rw [l,l,sub_self]
        simp [t,mul_pow,unit]

end MathlibExt.Probability.UnsignedSamplerRectangleComponents
