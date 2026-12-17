/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Conditional cuts on two banks of vertex pairs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37, p. 31. Vadhan defines a graph cut. The paired pins, four conditional mean
cuts and their full price ambiguity are derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.OneSidedPairPinCutFibers
open Finset

/-- **Four conditional cut means for one pinned left pair and one pinned right pair.**
$K$ is the mean with all matched pairs independently opposite in uniform orientations.
Pin each named pair either in its given orientation or with both endpoints positive.
Its internal weight is $m$ on the left or $n$ on the right. The four cross weights
$a,b,c,d$ are in row-major order with the positive endpoint first in each bank. All
other pairs keep their random orientation. The outputs are twice the conditional means.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37, p. 31. Vadhan defines the cut of a graph. These four partially
randomized paired-shore cuts are defined here. -/
def pins (K m n a b c d : ℝ) :=
  (2*K-(a-b-c+d),2*K-2*m-(a-b+c-d),2*K-2*n-(a+b-c-d),2*K-2*m-2*n-(a+b+c+d))

/-- **One-sided pins leave exactly two families of matching-price shifts and one balance.**
Compare weighted graphs on the same two finite banks, each vertex belonging to a matched pair.
There are matching edges and arbitrary cross-bank weights but no others. Read the unpinned mean
and the four conditional means per named pair of pairs. The last cross weight in every block is
fixed. The other three change by the negative left shift, negative right shift, or their
negative sum as specified below. The two sums of matching shifts obey one constraint depending
on the bank sizes. No positivity is needed; for edge weights restrict both models to the desired
nonnegative domain.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37, p. 31. Vadhan uses cuts defined by separating the endpoints of edges.
The full ambiguity under the one-sided paired-pin design is derived here. -/
theorem fibers {I J : Type*} [Fintype I] [Fintype J] (m M : I → ℝ) (n N : J → ℝ)
    (a b c d A B C D : I → J → ℝ) :
    let mean := fun (m : I → ℝ) (n : J → ℝ) a b c d ↦ (∑ i,m i)+(∑ j,n j)+
      (∑ i,∑ j,(a i j+b i j+c i j+d i j))/2
    let K := mean m n a b c d; let H := mean M N A B C D
    let l := fun i ↦ M i-m i; let r := fun j ↦ N j-n j
    (K=H ∧ ∀ i j,pins K (m i) (n j) (a i j) (b i j) (c i j) (d i j)=
      pins H (M i) (N j) (A i j) (B i j) (C i j) (D i j)) ↔
      ((Fintype.card J:ℝ)-1)*(∑ i,l i)+((Fintype.card I:ℝ)-1)*(∑ j,r j)=0 ∧
      ∀ i j,A i j=a i j-l i-r j ∧ B i j=b i j-r j ∧ C i j=c i j-l i ∧ D i j=d i j := by
  intro mean K H l r
  let L := ∑ i,l i; let R := ∑ j,r j
  have bank (sh : ∀ i j,A i j=a i j-l i-r j ∧ B i j=b i j-r j ∧ C i j=c i j-l i ∧ D i j=d i j) :
      2*(K-H)=2*(((Fintype.card J:ℝ)-1)*L+((Fintype.card I:ℝ)-1)*R) := by
    have f i j : a i j+b i j+c i j+d i j-(A i j+B i j+C i j+D i j)=l i+r j+(l i+r j) := by
      obtain ⟨p,q,s,t⟩ := sh i j; rw [p,q,s,t]; ring
    have v : (∑ i,∑ j,(a i j+b i j+c i j+d i j))-(∑ i,∑ j,(A i j+B i j+C i j+D i j))=
        2*((Fintype.card J:ℝ)*L+(Fintype.card I:ℝ)*R) := by
      rw [←sum_sub_distrib]; simp_rw [←sum_sub_distrib,f,sum_add_distrib]
      simp only [sum_const,card_univ,nsmul_eq_mul,←mul_sum]; dsimp only [L,R]; ring
    have u : L=(∑ i,M i)-(∑ i,m i) := sum_sub_distrib ..
    have z : R=(∑ j,N j)-(∑ j,n j) := sum_sub_distrib ..
    dsimp only [K,H,mean]; linear_combination v+2*u+2*z
  constructor
  · rintro ⟨k,h⟩
    have sh i j : A i j=a i j-l i-r j ∧ B i j=b i j-r j ∧ C i j=c i j-l i ∧ D i j=d i j := by
      have z := h i j; simp only [pins,Prod.mk.injEq,←k] at z; obtain ⟨e,f,g,h⟩ := z
      dsimp only [l,r]; refine ⟨?_,?_,?_,?_⟩ <;> linarith
    refine ⟨?_,sh⟩; have e := bank sh; rw [k,sub_self,mul_zero] at e; change _*L+_*R=0; linarith
  · rintro ⟨balance,sh⟩; have e := bank sh; change _*L+_*R=0 at balance; rw [balance,mul_zero] at e
    have h : K=H := by linarith
    refine ⟨h,?_⟩; intro i j
    obtain ⟨p,q,s,t⟩ := sh i j; rw [p,q,s,t,←h]; dsimp only [pins,l,r]; ring_nf

end MathlibExt.Combinatorics.OneSidedPairPinCutFibers
