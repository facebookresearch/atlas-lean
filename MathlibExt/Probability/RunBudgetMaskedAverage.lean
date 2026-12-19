/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-!
# Missing positive totals at a global run budget

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan formulates average estimation from an oracle.
The masked binary completion interval at fixed run count is derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.RunBudgetMaskedAverage

/-- **Run-length layouts inside occupied oracle gaps separated by observed zeros.**
In each occupied gap list the nonempty positive run lengths. A single zero between
neighboring runs is mandatory, and surplus spacing can be filled by zeros. Record the
number of occupied gaps, the total number of positive runs, and the total positive mass.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan asks for an average from oracle access. The
masked-gap run experiment is defined here. -/
def layout (L : ℕ) : ℕ → ℕ → ℕ → Prop
  | 0,r,w => r=0 ∧ w=0
  | g+1,r,w => ∃ ds : List ℕ,ds≠[] ∧ (∀ x∈ds,0<x) ∧ ds.sum+(ds.length-1)≤L ∧
      ∃ R W, layout L g R W ∧ r=ds.length+R ∧ w=ds.sum+W

private theorem single (L r w : ℕ) :
    (∃ ds : List ℕ,ds≠[] ∧ (∀ x∈ds,0<x) ∧ ds.length=r ∧ ds.sum=w ∧ w+(r-1)≤L) ↔
      0<r ∧ r≤w ∧ w+r≤L+1 := by
  constructor
  · rintro ⟨ds,ne,p,rfl,rfl,c⟩
    have lower (v : List ℕ) (pos : ∀ x∈v,0<x) : v.length≤v.sum := by
      induction v with
      | nil => simp
      | cons x xs ih =>
        have h := pos x (by simp); have k := ih (fun y hy ↦ pos y (by simp [hy]))
        simp only [List.length_cons,List.sum_cons]; omega
    have h := lower ds p; have live := List.length_pos_iff.mpr ne; omega
  · rintro ⟨live,lo,hi⟩; cases r with
    | zero => omega
    | succ k =>
      refine ⟨(w-k)::List.replicate k 1,by simp,?_,by simp,?_,by omega⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl|hx
        · omega
        · have eq : x=1 := List.eq_of_mem_replicate hx; omega
      · simp; omega

private theorem layer (L g r w : ℕ) : layout L g r w ↔
    g≤r ∧ r≤g*((L+1)/2) ∧ r≤w ∧ w+r≤g*(L+1) := by
  induction g generalizing r w with
  | zero => simp [layout]; omega
  | succ g ih =>
    let c := (L+1)/2
    rw [Nat.succ_mul,Nat.succ_mul]
    constructor
    · rintro ⟨ds,ne,pos,fit,R,W,h,rfl,rfl⟩
      obtain ⟨_,_,_⟩ := (single L ds.length ds.sum).mp ⟨ds,ne,pos,rfl,rfl,fit⟩
      obtain ⟨_,_,_,_⟩ := (ih R W).mp h; omega
    · rintro ⟨low,cap,base,space⟩
      let k := max 1 (r-g*c); let R := r-k
      have posC : 0<c := by
        by_contra! n; have e : c=0 := by omega
        change r≤g*c+c at cap; rw [e] at cap; simp at cap; omega
      have split : 0<k ∧ k≤c ∧ g≤R ∧ R≤g*c ∧ k+R=r := by
        have h : g≤g*c := Nat.le_mul_of_pos_right _ posC
        change r≤g*c+c at cap; dsimp only [R,k]; omega
      let v := max k (w-(g*(L+1)-R)); let W := w-v
      have twice : 2*R≤g*(L+1) := by
        have h := Nat.mul_le_mul_left g (show 2*c≤L+1 by dsimp [c]; omega)
        rw [← Nat.mul_assoc,mul_comm g 2,Nat.mul_assoc] at h; omega
      have kfit : 2*k≤L+1 := by dsimp only [c] at split; omega
      have divs : k≤v ∧ v+k≤L+1 ∧ R≤W ∧ W+R≤g*(L+1) ∧ v+W=w := by dsimp only [v,W]; omega
      obtain ⟨ds,nd,p,sz,tot,fit⟩ := (single L k v).mpr ⟨split.1,divs.1,divs.2.1⟩
      have tail := (ih R W).mpr ⟨split.2.2.1,split.2.2.2.1,divs.2.2.1,divs.2.2.2.1⟩
      exact ⟨ds,nd,p,by simpa only [sz,tot] using fit,R,W,tail,by omega,by omega⟩

/-- **The missing positive total fills an integer interval at fixed global run budget.**
Allow at most $m$ occupied gaps, each with $L$ missing bits. To realize $r$ positive runs
and $w$ positive bits it is necessary and sufficient that the run capacity is not exceeded,
that there is at least one bit per run, and that after reserving separators there is enough
room in the smaller of $m$ and $r$ occupied gaps. The same statement handles empty gaps or
an all-zero hidden word. Dividing by the known domain size gives the missing mean contribution.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan formulates oracle average estimation. This
exact completion interval for masked binary gaps is proved here. -/
theorem spectrum (L m r w : ℕ) :
    (∃ g ≤ m, layout L g r w) ↔ r ≤ m * ((L + 1) / 2) ∧ r ≤ w ∧ w + r ≤ min m r * (L + 1) := by
  constructor
  · rintro ⟨g,gm,h⟩; obtain ⟨gr,cap,low,high⟩ := (layer ..).mp h
    exact ⟨cap.trans (Nat.mul_le_mul_right _ gm),low,
      high.trans (Nat.mul_le_mul_right _ (le_min gm gr))⟩
  · rintro ⟨cap,low,high⟩
    refine ⟨min m r,min_le_left ..,(layer ..).mpr ⟨min_le_right ..,?_,low,high⟩⟩
    by_cases le : m≤r
    · simpa [min_eq_left le] using cap
    · rw [min_eq_right (by omega)]; by_cases z : (L+1)/2=0
      · rw [z,Nat.mul_zero] at cap ⊢; exact cap
      · exact Nat.le_mul_of_pos_right _ (by omega)

end MathlibExt.Probability.RunBudgetMaskedAverage
