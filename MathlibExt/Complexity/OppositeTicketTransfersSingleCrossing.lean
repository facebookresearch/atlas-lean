/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset

/-- **Two opposite one-ticket transfers can reverse monochrome sampling odds only once.**
In four blocks with sizes $u,w+1,z+1,v$, move one ticket from the second to the first and
one from the third to the fourth. Assume $0<u<w\le z<v$ and $v-z<w-u$. Sample distinct
tickets uniformly without replacement. At sample size two the transfers strictly reduce
the probability all sampled tickets belong to one block. At size $v+1$ they strictly
increase it. Once the new probability meets or exceeds the old one, it is strictly higher
at every larger size through $v+1$. Thus at most one size can tie in this range. At still
larger feasible sizes both monochrome events are impossible. The formulas count the
favorable subsets before division by the common sample-space size. The regression
checks several actual subset counts around an interior switch.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, provides the finite sampling-space convention.
The single-crossing statement for opposite inventory transfers is derived here. -/
theorem opposite_ticket_transfers_single_crossing (u w z v : ℕ) (live : 0 < u) (uw : u < w)
    (wz : w ≤ z) (zv : z < v) (width : v - z < w - u) :
    let C := fun (a b c d k : ℕ) => a.choose k+b.choose k+c.choose k+d.choose k
    let old := C u (w+1) (z+1) v; let new := C (u+1) w z (v+1)
    new 2 < old 2 ∧ old (v+1)<new (v+1) ∧
      (∀ i j : ℕ,2 ≤ i → i < j → j≤v+1 → old i≤new i → old j < new j) ∧
      ∀ j>v+1,new j=0 ∧ old j=0 := by
  intro C old new
  let bank := fun (b l r : ℕ) => ∑ j∈range l,(b+j).choose r
  have telescope b l r : bank b l r+b.choose (r+1)=(b+l).choose (r+1) := by
    induction l with
    | zero => simp [bank]
    | succ l ih =>
      change (∑ j∈range (l+1),(b+j).choose r)+_= _
      rw [sum_range_succ,show b+(l+1)=b+l+1 by omega,Nat.choose_succ_succ]
      dsimp only [bank] at ih; simp only [Nat.succ_eq_add_one] at *; omega
  let low := bank u (w-u); let high := bank z (v-z)
  have rel r : new (r+2)+low r=old (r+2)+high r := by
    have L := telescope u (w-u) r; have H := telescope z (v-z) r
    rw [Nat.add_sub_of_le uw.le] at L; rw [Nat.add_sub_of_le zv.le] at H
    dsimp only [new,old,C]
    rw [Nat.choose_succ_succ,Nat.choose_succ_succ,Nat.choose_succ_succ,Nat.choose_succ_succ]
    dsimp only [low,high]; simp only [Nat.succ_eq_add_one,add_assoc,one_add_one_eq_two] at *; omega
  have mulNext b r : (r+1)*b.choose (r+1)=(b-r)*b.choose r := by
    by_cases h : r≤b
    · have eq := Nat.add_one_mul_choose_eq b r
      rw [Nat.choose_succ_succ] at eq
      have sub : (b-r)*b.choose r+r*b.choose r=b*b.choose r := by
        rw [←Nat.add_mul,Nat.sub_add_cancel h]
      nlinarith only [eq,sub]
    · rw [Nat.choose_eq_zero_of_lt (by omega : b<r+1),Nat.sub_eq_zero_of_le (by omega : b≤r)]; simp
  have highPos r (h : r<v) : 0<high r := by
    let last := v-z-1; have endp : z+last=v-1 := by dsimp only [last]; omega
    have ix : last∈range (v-z) := mem_range.mpr (by dsimp only [last]; omega)
    exact (Nat.choose_pos (show r≤z+last by omega)).trans_le
      (single_le_sum (f:=fun j => (z+j).choose r) (fun _ _ => Nat.zero_le _) ix)
  have out r (h : w≤r) : low r=0 := by
    apply sum_eq_zero; intro i hi; have hh := mem_range.mp hi; apply Nat.choose_eq_zero_of_lt; omega
  have more r (endp : r+1<v) (e : low r≤high r) : low (r+1)<high (r+1) := by
    by_cases h : w≤r
    · rw [out _ (by omega)]; exact highPos _ endp
    · have lc : (r+1)*low (r+1)≤(w-1-r)*low r := by
        dsimp only [low,bank]; rw [mul_sum,mul_sum]; apply sum_le_sum; intro j hj
        rw [mulNext]; apply Nat.mul_le_mul_right; have := mem_range.mp hj; omega
      have hc : (z-r)*high r≤(r+1)*high (r+1) := by
        dsimp only [high,bank]; rw [mul_sum,mul_sum]; apply sum_le_sum; intro j _
        rw [mulNext]; apply Nat.mul_le_mul_right; omega
      have pos : 0<high r := highPos _ (by omega)
      have strict := Nat.mul_lt_mul_of_pos_right (show w-1-r<z-r by omega) pos
      have mid := Nat.mul_le_mul_left (w-1-r) e
      exact Nat.lt_of_mul_lt_mul_left (lc.trans_lt (mid.trans_lt (strict.trans_le hc)))
  have chain i j (lt : i < j) (endp : j<v) (start : low i≤high i) : low j<high j := by
    induction j,lt using Nat.le_induction with
    | base => exact more i endp start
    | succ j hj ih => exact more j endp (ih (by omega)).le
  refine ⟨?_,?_,?_,?_⟩
  · have e := rel 0
    simp only [low,high,bank,Nat.choose_zero_right,sum_const,card_range,nsmul_eq_mul,mul_one,
      Nat.cast_id,Nat.zero_add] at e
    omega
  · have e := rel (v-1); rw [show v-1+2=v+1 by omega,out _ (by omega),add_zero] at e
    have p := highPos (v-1) (by omega); omega
  · intro i j pi lt cap comp; have L := rel (i-2); have R := rel (j-2)
    rw [Nat.sub_add_cancel pi] at L; rw [Nat.sub_add_cancel (by omega : 2≤j)] at R
    have next := chain (i-2) (j-2) (by omega) (by omega) (by omega); omega
  · intro j h; dsimp only [new,old,C]
    simp [Nat.choose_eq_zero_of_lt (show u+1<j by omega),
      Nat.choose_eq_zero_of_lt (show w<j by omega),
      Nat.choose_eq_zero_of_lt (show z<j by omega),Nat.choose_eq_zero_of_lt (show v+1<j by omega),
      Nat.choose_eq_zero_of_lt (show u<j by omega),Nat.choose_eq_zero_of_lt (show w+1<j by omega),
      Nat.choose_eq_zero_of_lt (show z+1<j by omega),Nat.choose_eq_zero_of_lt (show v<j by omega)]

end MathlibExt.Probability
