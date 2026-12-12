/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability

/-- Product of $m$ successive clock mass ratios beginning at $k$. -/
def leadProduct (r : ℕ → ℝ) (k : ℕ) : ℕ → ℝ
  | 0 => 1
  | m+1 => leadProduct r k m*r (k+m)

/-- **Three absolute lead slices force a constant or alternating clock-ratio pair.**
For independent positive integer clock masses with successive ratios $r_k,s_k$, divide
an unordered lead-$d$ cell at first time $k$ by its tie mass. For $d>0$ the result is
the sum of the two forward ratio products. Assume the two ratios differ at every site.
Invariance in $k$ of just the first three lead slices is equivalent to invariance of all
positive slices: either both ratio sequences are constant or they exchange at every tick.
This describes independence of first time and absolute lead whenever the clocks normalize.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, fixes a positive finite reference law. The
nondegenerate two-period classification of absolute lead profiles for two independent discrete
clocks is proved here. -/
theorem unlabelled_clock_lead_rigidity (r s : ℕ → ℝ) (pr : ∀ i, 0 < r i) (ps : ∀ i, 0 < s i)
    (ne : ∀ i, r i ≠ s i) :
    let L := fun k n => leadProduct r k n+leadProduct s k n
    let steady := ∀ k,r (k+1)=r k ∧ s (k+1)=s k
    let flip := ∀ k,r (k+1)=s k ∧ s (k+1)=r k
    ((∀ k,∀ d∈({1,2,3}:Finset ℕ),L k d=L 0 d) ↔ steady ∨ flip) ∧
      ((steady ∨ flip) ↔ ∀ k d,L k d=L 0 d) := by
  classical
  intro L steady flip
  have detect (data : ∀ k,∀ d∈({1,2,3}:Finset ℕ),L k d=L 0 d) : steady ∨ flip := by
    let m := (r 0+s 0)/2; let a := fun k => r k-m
    have pm : 0<m := by dsimp only [m]; linarith only [pr 0,ps 0]
    have rr k : r k=m+a k := by dsimp only [a]; ring
    have ss k : s k=m-a k := by
      have z := data k 1 (by simp); simp only [L,leadProduct,Nat.add_zero,one_mul] at z
      dsimp only [m,a]; linarith only [z]
    have nz k : a k≠0 := by intro eq; apply ne k; rw [rr k,ss k,eq]; ring
    have pair k : a k*a (k+1)=a 0*a 1 := by
      have z := data k 2 (by simp); simp only [L,leadProduct,Nat.add_zero,Nat.zero_add,one_mul] at z
      rw [rr k,rr (k+1),ss k,ss (k+1),rr 0,rr 1,ss 0,ss 1] at z; linarith only [z]
    have per k : a (k+2)=a k := by
      apply mul_left_cancel₀ (nz (k+1)); linarith only [pair k,pair (k+1)]
    have three k : a k*a (k+2)=a 0*a 2 := by
      have z := data k 3 (by simp); simp only [L,leadProduct,Nat.add_zero,Nat.zero_add,one_mul] at z
      rw [rr k,rr (k+1),rr (k+2),ss k,ss (k+1),ss (k+2),rr 0,rr 1,rr 2,ss 0,ss 1,ss 2] at z
      apply mul_left_cancel₀ pm.ne'; linear_combination z/2-m*(pair k)-m*(pair (k+1))+m*(pair 1)
    have sqr := three 1; rw [per 1,per 0] at sqr
    have dich := mul_eq_zero.mp (show (a 1-a 0)*(a 1+a 0)=0 by linear_combination sqr)
    rcases dich with same|opp
    · have fixed k : a (k+1)=a k := by
        induction k with
        | zero => exact sub_eq_zero.mp same
        | succ k ih => exact (per k).trans ih.symm
      left; intro k; rw [rr (k+1),ss (k+1),rr k,ss k,fixed k]; exact ⟨rfl,rfl⟩
    · have alt k : a (k+1)= -a k := by
        induction k with
        | zero => linarith only [opp]
        | succ k ih => rw [show k+1+1=k+2 by omega,per,ih,neg_neg]
      right; intro k; rw [rr (k+1),ss (k+1),rr k,ss k,alt]; constructor <;> ring
  have all (v : steady ∨ flip) k d : L k d=L 0 d := by
    have adj i : L (i+1) d=L i d := by
      rcases v with c|c
      · have z m : leadProduct r (i+1) m=leadProduct r i m ∧
          leadProduct s (i+1) m=leadProduct s i m := by
          induction m with
          | zero => exact ⟨rfl,rfl⟩
          | succ m ih =>
            simp only [leadProduct,ih.1,ih.2,show i+1+m=(i+m)+1 by omega,
              (c (i+m)).1,(c (i+m)).2,and_self]
        exact congrArg₂ (·+·) (z d).1 (z d).2
      · have z m : leadProduct r (i+1) m=leadProduct s i m ∧
          leadProduct s (i+1) m=leadProduct r i m := by
          induction m with
          | zero => exact ⟨rfl,rfl⟩
          | succ m ih =>
            simp only [leadProduct,ih.1,ih.2,show i+1+m=(i+m)+1 by omega,
              (c (i+m)).1,(c (i+m)).2,and_self]
        dsimp only [L]; rw [(z d).1,(z d).2,add_comm]
    induction k with
    | zero => rfl
    | succ k ih => exact (adj k).trans ih
  exact ⟨⟨detect,fun v k d _ => all v k d⟩,⟨all,fun e => detect (fun k d _ => e k d)⟩⟩

end MathlibExt.Probability
