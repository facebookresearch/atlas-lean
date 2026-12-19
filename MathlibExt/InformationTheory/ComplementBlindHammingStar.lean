/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Complement-blind agreement probes with one anchor

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, indexed Hamming agreement, pp. 132–134. Vadhan measures the fraction of coordinates agreeing
with a reference. The unoriented probe inverse is derived here using integer signed agreement.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.ComplementBlindHammingStar
open Finset
variable {I : Type*} [Fintype I]

/-- **Squared signed agreement after toggling selected reference coordinates.**
A binary word is encoded by signs relative to a reference. The agreement minus disagreement
count is its sign sum. Flipping a reference subset subtracts twice its sign sum. Squaring
makes the report invariant to interchanging the probe with its complement.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, indexed Hamming agreement, pp. 132–134. Vadhan measures Hamming agreement by coordinates.
The complement-blind integer observation is defined here. -/
def score (x : I → ℤ) (S : Finset I) := ((∑ i,x i)-2*(∑ i ∈ S,x i))^2

/-- **An anchored pair-probe star resolves the balanced-word ambiguity.**
On a finite nonempty binary alphabet of sites with signs in $\{-1,1\}$, compare the
baseline and all single-flip probes without their orientation. A nonzero sign sum leaves
only a global complement. Adding the double flips through one fixed site gives the same
conclusion for every word. Two balanced four-site words agree on all singleton readings
yet are neither equal nor global complements.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, indexed Hamming agreement, pp. 132–134. Vadhan compares a word with a reference by Hamming
distance. The complement-blind fiber and the role of the star are proved here. -/
theorem recover [DecidableEq I] (o : I) (x y : I → ℤ)
    (hx : ∀ i, x i = 1 ∨ x i = -1) (hy : ∀ i, y i = 1 ∨ y i = -1) :
    let singles := score x ∅=score y ∅ ∧ ∀ i,score x {i}=score y {i}
    let same := x=y ∨ ∀ i,x i= -y i
    (singles → (∑ i,x i)≠0 → same) ∧
      ((singles ∧ ∀ i,i≠o → score x {o,i}=score y {o,i}) ↔ same) ∧
      (let f : Fin 4 → ℤ := ![1,1,-1,-1]; let g : Fin 4 → ℤ := ![1,-1,1,-1]
       score f ∅=score g ∅ ∧ (∀ i,score f {i}=score g {i}) ∧ f≠g ∧ ¬∀ i,f i= -g i) := by
  classical
  intro singles same
  let s := ∑ i,x i; let t := ∑ i,y i
  have xx i : x i^2=1 := by rcases hx i with h|h <;> rw [h] <;> decide
  have yy i : y i^2=1 := by rcases hy i with h|h <;> rw [h] <;> decide
  have raw (h : singles) : s^2=t^2 ∧ ∀ i,s*x i=t*y i := by
    have base : s^2=t^2 := by simpa [score,s,t] using h.1
    refine ⟨base,?_⟩; intro i; have v := h.2 i
    have z : (s-2*x i)^2=(t-2*y i)^2 := by simpa [score,s,t] using v
    nlinarith only [base,z,xx i,yy i]
  have easy (h : singles) (nz : s≠0) : same := by
    obtain ⟨base,bySite⟩ := raw h; have eq : (s-t)*(s+t)=0 := by linear_combination base
    rcases mul_eq_zero.mp eq with e|e
    · left; apply funext; intro i; have z := bySite i; rw [← sub_eq_zero.mp e] at z
      exact mul_left_cancel₀ nz z
    · right; intro i; apply mul_left_cancel₀ nz; have z := bySite i
      linear_combination z+y i*e
  refine ⟨easy,⟨?_,?_⟩,?_⟩
  · rintro ⟨h,pair⟩; by_cases nz : s≠0; · exact easy h nz
    have sz := not_ne_iff.mp nz; have tz : t=0 := by nlinarith only [(raw h).1,sz,sq_nonneg t]
    have star i : x o*x i=y o*y i := by
      by_cases io : i=o
      · subst i; nlinarith only [xx o,yy o]
      · have ne : o ∉ ({i} : Finset I) := by simpa using Ne.symm io
        have z := pair i io
        simp only [score,sum_insert ne,sum_singleton] at z
        change (s-2*(x o+x i))^2=(t-2*(y o+y i))^2 at z
        rw [sz,tz] at z; nlinarith only [z,xx i,yy i,xx o,yy o]
    rcases hx o with a|a <;> rcases hy o with b|b
    · left; funext i; simpa [a,b] using star i
    · right; intro i; simpa [a,b] using star i
    · right; intro i; have e := star i; rw [a,b] at e; linarith
    · left; funext i; simpa [a,b] using star i
  · intro eq; have all S : score x S=score y S := by
      rcases eq with rfl|eq; · rfl
      dsimp [score]; simp_rw [eq,sum_neg_distrib]; ring
    exact ⟨⟨all ∅,fun i ↦ all {i}⟩,fun i _ ↦ all {o,i}⟩
  · intro f g; decide

end MathlibExt.InformationTheory.ComplementBlindHammingStar
