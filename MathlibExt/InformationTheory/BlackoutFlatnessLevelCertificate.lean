/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Retained ticket flatness after one complete label loss

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan models flat sources by uniform subsets of a population. The
cap-constrained thinning followed by adversarial whole-label loss is derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.BlackoutFlatnessLevelCertificate
open Finset

/-- **Fractional flatness after deletion of any one entire output label.** At total
$T$, deleting label $j$ must leave at least one ticket. For every different label
$i$ the surviving count at $i$ is at most the specified fraction of the remaining
population. All tickets within the surviving population have equal probability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan defines flat sources by uniformity on a finite subset. The
additional whole-label deletion requirement is defined here. -/
def safe {I : Type*} (x : I → ℕ) (T : ℕ) (p : ℝ) :=
  (∀ j,x j<T) ∧ ∀ i j,i≠j → (x i:ℝ)+p*x j≤p*T

private theorem level {I : Type*} [Fintype I] (c : I → ℕ) (T : ℕ) (cap : T ≤ ∑ i, c i) :
    ∃ b : I → ℕ,(∀ i,b i≤c i) ∧ (∑ i,b i)=T ∧ ∀ i,b i<c i → ∀ j,b j≤b i+1 := by
  classical
  induction T with
  | zero => exact ⟨0,by simp,by simp,by simp⟩
  | succ T ih =>
    obtain ⟨b,h,sum,lev⟩ := ih (by omega)
    let S := univ.filter (fun i ↦ b i<c i)
    have ne : S.Nonempty := by
      by_contra no; have eq i : b i=c i := le_antisymm (h i) (by
        by_contra! lt; exact no ⟨i,mem_filter.mpr ⟨mem_univ _,lt⟩⟩)
      simp only [eq] at sum; omega
    obtain ⟨k,hk,low⟩ := exists_min_image S b ne; have room := (mem_filter.mp hk).2
    let z := fun i ↦ b i+(if i=k then 1 else 0)
    refine ⟨z,?_,?_,?_⟩
    · intro i; by_cases e : i=k
      · subst i; simp only [z,ite_true]; omega
      · simpa only [z,ite_eq_right e,add_zero] using h i
    · simp [z,sum_add_distrib,sum]
    · intro i hi j; by_cases e : i=k
      · subst i; have v := lev k room j; simp only [z,ite_true]; split_ifs <;> omega
      · have v : b i<c i := by simpa only [z,ite_eq_right e,add_zero] using hi
        have lower := low i (mem_filter.mpr ⟨mem_univ _,v⟩); have bound := lev i v j
        dsimp only [z]; by_cases f : j=k <;> simp only [e,f,ite_true,ite_false,add_zero] <;> omega

private theorem tails {I : Type*} [Fintype I] (b c x : I → ℕ) (T : ℕ)
    (cap : ∀ i, b i ≤ c i) (lev : ∀ i, b i < c i → ∀ j, b j ≤ b i + 1)
    (cx : ∀ i, x i ≤ c i) (sb : (∑ i, b i) = T) (sx : (∑ i, x i) = T) (k : ℕ) :
    (∑ i,(b i-k))≤∑ i,(x i-k) := by
  classical
  by_cases stop : ∀ i,b i≤k
  · simp only [Nat.sub_eq_zero_of_le (stop _),sum_const_zero,Nat.zero_le]
  · push Not at stop; obtain ⟨j,tall⟩ := stop
    have cmp i : min (x i) k≤min (b i) k := by
      by_cases e : b i=c i
      · rw [e]; exact min_le_min_right k (cx i)
      · have a := lev i (lt_of_le_of_ne (cap i) e) j; omega
    have eq (z : I → ℕ) : (∑ i,min (z i) k)+(∑ i,(z i-k))=∑ i,z i := by
      rw [←sum_add_distrib]; apply sum_congr rfl; intro i _; omega
    have a := eq b; have d := eq x; rw [sb] at a; rw [sx] at d
    have s := sum_le_sum (s:=univ) (fun i _ ↦ cmp i); omega

/-- **A single capped integer inventory is optimal for every one-label-loss threshold.**
Retain $T$ tickets under arbitrary caps on finitely many named labels. One can choose the same
inventory for every threshold $p$ between zero and one: if any allocation of that size has
post-blackout flatness $p$, so does the chosen one. Every unsaturated bin of that inventory is
at most one ticket below any other bin. This does not require evenly sized initial classes,
divisibility, or positive capacity at every label.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan uses uniform finite supports as flat sources. This
simultaneous capped thinning design under renormalized post-loss flatness is derived here. -/
theorem certificate {I : Type*} [Fintype I] [Nontrivial I] (c : I → ℕ) (T : ℕ)
    (capacity : T ≤ ∑ i, c i) :
    ∃ b : I → ℕ,(∀ i,b i≤c i) ∧ (∑ i,b i)=T ∧ (∀ i,b i<c i → ∀ j,b j≤b i+1) ∧
      ∀ p∈Set.Icc (0:ℝ) 1,(∃ x : I → ℕ,(∀ i,x i≤c i) ∧ (∑ i,x i)=T ∧ safe x T p) ↔ safe b T p := by
  classical
  obtain ⟨b,cb,sb,lev⟩ := level c T capacity; refine ⟨b,cb,sb,lev,?_⟩
  intro p hp; constructor
  · rintro ⟨x,cx,sx,ok⟩
    have major := tails b c x T cb lev cx sb sx
    obtain ⟨o,_,high⟩ := exists_max_image univ x univ_nonempty
    obtain ⟨k,ko⟩ := exists_ne o
    have ne : (univ.erase o).Nonempty := ⟨k,mem_erase.mpr ⟨ko,mem_univ _⟩⟩
    obtain ⟨l,hl,second⟩ := exists_max_image (univ.erase o) x ne
    have one i : b i≤x o := by
      have u := major (x o)
      have v := single_le_sum (s:=univ) (fun j _ ↦ Nat.zero_le (b j-x o)) (mem_univ i)
      have z j : x j-x o=0 := Nat.sub_eq_zero_of_le (high j (mem_univ j))
      simp only [z,sum_const_zero] at u; omega
    have lower (i : I) (h : i∈univ.erase o) : x i-x l=0 := Nat.sub_eq_zero_of_le (second i h)
    have tail := sum_erase_add univ (fun i ↦ x i-x l) (mem_univ o)
    rw [sum_eq_zero lower,zero_add] at tail
    refine ⟨fun i ↦ (one i).trans_lt (ok.1 o),?_⟩; intro i j diff
    have a := single_le_sum (s:=univ.erase i) (fun k _ ↦ Nat.zero_le (b k-x l))
      (mem_erase.mpr ⟨Ne.symm diff,mem_univ j⟩)
    have h := sum_erase_add univ (fun k ↦ b k-x l) (mem_univ i)
    have m := major (x l); rw [←tail] at m; have upper := high l (mem_univ l)
    have both : b i+b j≤x o+x l := by omega
    have s : (b i:ℝ)+(b j:ℝ)≤(x o:ℝ)+(x l:ℝ) := by exact_mod_cast both
    have t : (b i:ℝ)≤(x o:ℝ) := by exact_mod_cast one i
    have z := ok.2 o l (Ne.symm (mem_erase.mp hl).1)
    nlinarith only [z,mul_nonneg hp.1 (sub_nonneg.mpr s),
      mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr t)]
  · exact fun h ↦ ⟨b,cb,sb,h⟩

end MathlibExt.InformationTheory.BlackoutFlatnessLevelCertificate
