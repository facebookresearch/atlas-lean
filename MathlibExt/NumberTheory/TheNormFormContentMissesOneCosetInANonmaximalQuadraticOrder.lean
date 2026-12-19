/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.GroupTheory.Index
import Mathlib.Tactic

/-! # Content of a norm form in a nonmaximal quadratic order -/

namespace MetaMathlibExt
open Ideal
private abbrev R (d : ℤ) := Zsqrtd d
private abbrev t (d : ℤ) : R d := ⟨1,1⟩
private def I (d : ℤ) : Ideal (R d) := span {2,t d}
private abbrev v (d x y : ℤ) : R d := ⟨2*x+y,y⟩
private lemma lat (k : ℤ) (z : R (4 * k + 1)) : z∈I _ ↔ ∃ x y : ℤ, v _ x y=z := by
  rw [I,mem_span_pair]; constructor
  · rintro ⟨⟨i,j⟩,⟨a,b⟩,rfl⟩; exact ⟨i-j+2*k*b,2*j+a+b,by apply Zsqrtd.ext <;> dsimp <;> ring⟩
  · rintro ⟨x,y,rfl⟩; exact ⟨x,y,by apply Zsqrtd.ext <;> simp [t]; ring⟩
private lemma conjugate (d : ℤ) : (I d).map (starRingEnd _)=I d := by
  rw [I,Ideal.map_span,Set.image_pair]; change span {(2:R d),(⟨1,-1⟩:R d)}=span {2,t d}
  have T : (⟨1,-1⟩:R d)=2-t d := by apply Zsqrtd.ext <;> simp [t]
  rw [T]; let x : R d := 2; let y := t d
  have pair (u v : R d) : span {u,u-v}≤span {u,v} := by
    let S := span {u,v}; have U : u∈S := subset_span (by simp)
    have V : v∈S := subset_span (by simp)
    apply span_le.mpr; rintro _ (rfl|h)
    · exact U
    · obtain rfl := Set.mem_singleton_iff.mp h; exact S.sub_mem U V
  refine le_antisymm (pair x y) ?_; simpa only [sub_sub_cancel] using pair x (x-y)
private lemma product (k : ℤ) :
    I (4*k+1)*I (4*k+1)=span {(2:R (4*k+1))}*I (4*k+1) := by
  let d := 4*k+1
  have m2 : (2:R d)∈I d := subset_span (Set.mem_insert ..)
  have le : span {(2:R d)}≤I d := (span_singleton_le_iff_mem _).mpr m2
  apply le_antisymm
  · apply Ideal.mul_le.mpr; intro z Z w W
    obtain ⟨x,y,rfl⟩ := (lat k z).mp Z; obtain ⟨a,b,rfl⟩ := (lat k w).mp W
    let m := x*a+k*y*b; let n := x*b+y*a+y*b
    have mem : v d m n∈I d := (lat k _).mpr ⟨m,n,rfl⟩
    apply mem_span_singleton_mul.mpr; refine ⟨v d m n,mem,?_⟩
    apply Zsqrtd.ext <;> dsimp [v,d,m,n] <;> ring
  · exact Ideal.mul_le.mpr fun x hx y hy ↦ Ideal.mul_mem_mul (le hx) hy
private lemma gap (k : ℤ) :
    let d := 4*k+1; let J := span {(2:R d)}*I d; let H := span {(4:R d)}
    H<J ∧ H.toAddSubgroup.relIndex J.toAddSubgroup=2 ∧ (⟨2,2⟩:R d)∈J ∧ (⟨2,2⟩:R d)∉H := by
  let d := 4*k+1; let J := span {(2:R d)}*I d; let H := span {(4:R d)}
  have memJ (z : R d) : z∈J ↔ ∃ i j : ℤ, z=⟨4*i+2*j,2*j⟩ := by
    dsimp only [J]; rw [mem_span_singleton_mul]; constructor
    · rintro ⟨w,M,rfl⟩; obtain ⟨i,j,rfl⟩ := (lat k w).mp M
      exact ⟨i,j,by apply Zsqrtd.ext <;> dsimp <;> ring⟩
    · rintro ⟨i,j,rfl⟩; exact ⟨v d i j,(lat k _).mpr ⟨i,j,rfl⟩,by
        apply Zsqrtd.ext <;> dsimp <;> ring⟩
  have memH (z : R d) : z∈H ↔ 4∣z.re ∧ 4∣z.im := by
    dsimp only [H]; rw [mem_span_singleton]; constructor
    · rintro ⟨⟨a,b⟩,rfl⟩; exact ⟨⟨a,by simp⟩,⟨b,by simp⟩⟩
    · rintro ⟨⟨a,A⟩,⟨b,B⟩⟩; exact ⟨⟨a,b⟩,by apply Zsqrtd.ext <;> simpa using ‹_›⟩
  let w : R d := ⟨2,2⟩; have W : w∈J := (memJ _).mpr ⟨0,1,by apply Zsqrtd.ext <;> norm_num [w]⟩
  have N : w∉H := fun h ↦ (by decide : ¬(4:ℤ)∣2) ((memH _).mp h).1
  have le : H≤J := (span_singleton_le_iff_mem _).mpr
    ((memJ _).mpr ⟨1,0,by apply Zsqrtd.ext <;> norm_num⟩)
  have ne : H≠J := by intro eq; exact N (eq.symm ▸ W)
  refine ⟨lt_of_le_of_ne le ne,?_,W,N⟩
  apply AddSubgroup.relIndex_eq_two_iff_exists_notMem_and.mpr; refine ⟨w,W,N,?_⟩
  intro z Z; obtain ⟨i,j,rfl⟩ := (memJ z).mp Z; by_cases h : 2∣j
  · right; apply (memH _).mpr; dsimp; omega
  · left; apply (memH _).mpr; dsimp [w]; omega

/-- **In a nonmaximal quadratic order the content ideal misses one coset of the conjugate product.**
For $d$ congruent to one modulo four the binary norm takes values generating $4ℤ$ on
$(2,1+√d)$, while twice this ideal contains an extra coset represented by $2+2√d$.

Source: K. Conrad, [*Factoring in quadratic fields*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/quadraticgrad.pdf),
Example 5.5 and Remark 5.7, pp. 12–14. The exact quotient and value ideal are derived here. -/
public theorem the_norm_form_content_misses_one_coset_in_a_nonmaximal_quadratic_order
    (d : ℤ) (hd : d % 4 = 1) :
    let R := Zsqrtd d; let I : Ideal R := span {2,⟨1,1⟩}; let H : Ideal R := span {4}
    let J := I*I.map (starRingEnd R); let v (x y : ℤ) : R := ⟨2*x+y,y⟩
    (∀ z, z∈I ↔ ∃ x y, v x y=z) ∧ (∀ x y, (v x y).norm=4*x^2+4*x*y+(1-d)*y^2) ∧
    span {n : ℤ | ∃ z∈I, z.norm=n}=span {(4:ℤ)} ∧ I.map (starRingEnd R)=I ∧
    J=span {(2:R)}*I ∧ H<J ∧ H.toAddSubgroup.relIndex J.toAddSubgroup=2 ∧
    (⟨2,2⟩:R)∈J ∧ (⟨2,2⟩:R)∉H := by
  obtain ⟨k,rfl⟩ : ∃ k : ℤ, d=4*k+1 := ⟨d/4,by omega⟩
  change _ ∧ _ ∧ _ ∧ (I _).map _=I _ ∧ _
  have g := gap k; have J := product k; have C := conjugate (4*k+1)
  unfold I at C J g
  refine ⟨lat k,fun x y ↦ by dsimp [Zsqrtd.norm_def]; ring,?_,C,by rw [C,J],?_⟩
  · apply le_antisymm (span_le.mpr ?_) ((span_singleton_le_iff_mem _).mpr ?_)
    · rintro n ⟨z,Z,rfl⟩; obtain ⟨a,b,rfl⟩ := (lat k z).mp Z
      apply mem_span_singleton.mpr; refine ⟨a^2+a*b-k*b^2,?_⟩; dsimp [Zsqrtd.norm_def]; ring
    · apply subset_span; exact ⟨2,(lat k _).mpr ⟨1,0,by apply Zsqrtd.ext <;> norm_num [v]⟩,
        by norm_num [Zsqrtd.norm_def]⟩
  · rw [C,J]; exact g

end MetaMathlibExt
