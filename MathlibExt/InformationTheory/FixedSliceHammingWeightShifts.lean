/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-!
# Unknown mismatch costs with fixed-weight reference words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan counts differing coordinates for ordinary relative distance.
This inverse allows heterogeneous unknown costs and restricts the probes to one weight.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.FixedSliceHammingWeightShifts
open Finset

/-- **Mismatch bill of a signed-cost binary word against a probe.**
On finitely many sites, at a positive site the target bit is zero and its mismatch costs $x_i$;
at a negative site it is one with cost $-x_i$. A zero-cost bit has no observable orientation.
The set $S$ lists the ones of the probe. Its cardinality is held fixed in the experiment.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan uses the fraction of mismatches between words. This weighted
slice-restricted probe model is defined here. -/
def distance {I : Type*} [Fintype I] (x : I → ℝ) (S : Finset I) :=
  (∑ i,max 0 (-x i))+∑ i∈S,x i

/-- **The full slice deck leaves a shift on a clipped scalar level set.**
On finitely many sites, let $B$ be a nonempty proper probe mask. Read every probe of that size,
and put $B$ on the lowest signed-cost entries for the minimum-level conclusion. Equal decks are
precisely common translations preserving the scalar function below. Its minimum is attained
exactly when all shifted entries on $B$ are nonpositive and all those off $B$ are nonnegative.
Thus, on the minimum level an interval of shifts can survive. A separate two-site example has
two isolated shifts.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan defines distance by coordinate disagreement. This fiber and
its plateau for unknown signed costs on a fixed-cardinality probe slice are derived here. -/
theorem fibers {I : Type*} [Fintype I] (B : Finset I) (a b : I)
    (ha : a ∈ B) (hb : b ∉ B) (x y : I → ℝ) :
    let F := fun t : ℝ ↦ (∑ i,max 0 (-(x i+t)))+(B.card:ℝ)*t
    ((∀ S : Finset I,S.card=B.card → distance x S=distance y S) ↔
      ∃ t : ℝ,(∀ i,y i=x i+t) ∧ F t=F 0) ∧
      (∀ t,F t= -(∑ i∈B,x i) ↔ (∀ i∈B,x i+t≤0) ∧ ∀ i∉B,0≤x i+t) ∧
      (∀ t,-(∑ i∈B,x i)≤F t) ∧
      (∀ t : ℝ,max 0 (-(1+t))+max 0 (-(3+t))+t=0 ↔ t=0 ∨ t= -4) := by
  classical
  intro F
  have shift (t : ℝ) (v : ∀ i,y i=x i+t) (S : Finset I) (card : S.card=B.card) :
      distance y S=F t+(∑ i∈S,x i) := by
    dsimp only [distance,F]; simp only [v,sum_add_distrib,sum_const,nsmul_eq_mul,card]; ring
  have value (t : ℝ) : F t+(∑ i∈B,x i)=
      ∑ i,(if i∈B then max 0 (x i+t) else max 0 (-(x i+t))) := by
    have eq := sum_congr (s₁:=(univ : Finset I)) rfl (fun i _ ↦ show
      (if i∈B then max 0 (x i+t) else max 0 (-(x i+t)))=
        max 0 (-(x i+t))+(if i∈B then x i+t else 0) by split_ifs <;> grind)
    rw [eq,sum_add_distrib]; simp [F,sum_ite_mem,sum_add_distrib]; ring
  have nn t i : 0≤(if i∈B then max 0 (x i+t) else max 0 (-(x i+t))) := by
    split <;> exact le_max_left ..
  refine ⟨?_,?_,?_,?_⟩
  · constructor
    · intro obs; have cross i j (hi : i∈B) (hj : j∉B) : y i-x i=y j-x j := by
        let D := B.erase i; have dj : j∉D := fun h ↦ hj (mem_of_mem_erase h)
        have di : i∉D := by simp [D]
        have back : insert i D=B := insert_erase hi
        have size : (insert j D).card=B.card := by
          rw [←back,card_insert_of_notMem dj,card_insert_of_notMem di]
        have l := obs (insert j D) size; have r := obs (insert i D) (by rw [back])
        dsimp only [distance] at l r
        simp only [sum_insert dj,sum_insert di] at l r; linarith only [l,r]
      let t := y a-x a
      have slope i : y i=x i+t := by
        dsimp only [t]; by_cases h : i∈B
        · linarith only [cross i b h hb,cross a b ha hb]
        · linarith only [cross a i ha h]
      refine ⟨t,slope,?_⟩; have eq := obs B rfl; rw [shift t slope B rfl] at eq
      simpa [F,distance] using (add_right_cancel eq).symm
    · rintro ⟨t,h,eq⟩ S size; rw [shift t h S size,eq]; simp [distance,F]
  · intro t; constructor
    · intro e; have zero := value t; rw [e,neg_add_cancel] at zero
      have z := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ nn t i)).mp zero.symm
      constructor
      · intro i hi; have v := z i (mem_univ i); simpa [hi,max_eq_left_iff] using v
      · intro i hi; have v := z i (mem_univ i); simp [hi] at v; linarith only [v]
    · rintro ⟨l,r⟩; have z := value t
      have e i : (if i∈B then max 0 (x i+t) else max 0 (-(x i+t)))=0 := by
        by_cases h : i∈B
        · rw [ite_eq_left h,max_eq_left (l i h)]
        · rw [ite_eq_right h,max_eq_left (neg_nonpos.mpr (r i h))]
      simp only [e,sum_const_zero] at z; linarith only [z]
  · intro t; have v := sum_nonneg (s:=(univ : Finset I)) (fun i _ ↦ nn t i)
    rw [←value] at v; linarith
  · intro t; grind

end MathlibExt.InformationTheory.FixedSliceHammingWeightShifts
