/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic

/-!
# Median repair of overlapping bit quotas

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan describes sources uniform on finite supports. The closest
existing bit labeling with two output quotas is determined here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.OverlapBitEditMedian

/-- **Realizable counts of up-edits and down-edits in one region.** There are $s$
old ones among $n$ atoms. Switch $u$ zeros to ones and $v$ ones to zeros, ending
with $t$ ones. Each atom is edited at most once. The cost is $u+v$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan describes uniform finite supports. The counts for one region
of an overlapping-source repair are defined here. -/
def changes (n s t u v : ℤ) : Prop := 0≤u ∧ u≤n-s ∧ 0≤v ∧ v≤s ∧ s+u-v=t

private theorem localBill {n s t : ℤ} (hs : 0 ≤ s ∧ s ≤ n) (ht : 0 ≤ t ∧ t ≤ n) :
    changes n s t (max (t-s) 0) (max (s-t) 0) ∧
      ∀ u v,changes n s t u v → |t-s|≤u+v ∧ (|t-s|=u+v ↔ u=0 ∨ v=0) := by
  dsimp only [changes]; constructor
  · omega
  · intro u v h; rw [abs_eq_max_neg]; omega

private theorem penalty (a b c : ℤ) : ∀ z : ℤ,
    let l := min a (min b c); let h := max a (max b c); let m := a+b+c-l-h
    |z-a|+|z-b|+|z-c|=h-l+|z-m|+2*max (l-z) 0+2*max (z-h) 0 := by
  intro z l h m; dsimp only [l,h,m]; simp only [Int.abs_eq_natAbs]; omega

/-- **The clamped median gives every optimal quota repair for two flat supports.**
Let $n,a,b$ be the capacities of the intersection and two private parts. Give their
initial one counts $s,i,j$ and the new whole-support quotas $A,B$. Assume the shared
count interval is nonempty. Its projection of the median of $s,A-i,B-j$ is the unique
optimal shared count. At that count a repair is optimal exactly when no part uses both
up-edits and down-edits. The stated bill counts edits to shared atoms only once.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan describes flat finite sources. The closest bit labeling for
two prescribed counts and its equality conditions are proved here. -/
theorem optimum (n a b s i j A B : ℤ) (hs : 0 ≤ s ∧ s ≤ n) (hi : 0 ≤ i ∧ i ≤ a)
    (hj : 0 ≤ j ∧ j ≤ b) :
    let L := max 0 (max (A-a) (B-b)); let H := min n (min A B)
    let x := A-i; let y := B-j; let med := s+x+y-min s (min x y)-max s (max x y)
    let best := max L (min H med)
    let cost := fun z ↦ |z-s|+|z-x|+|z-y|
    let ok := fun z u v U V w t ↦ changes n s z u v ∧ changes a i (A-z) U V ∧ changes b j (B-z) w t
    L≤H → (∃ u v U V w t,ok best u v U V w t ∧ u+v+U+V+w+t=cost best) ∧
      ∀ z u v U V w t,ok z u v U V w t → cost best≤u+v+U+V+w+t ∧
        (cost best=u+v+U+V+w+t ↔ z=best ∧ (u=0 ∨ v=0) ∧ (U=0 ∨ V=0) ∧ (w=0 ∨ t=0)) := by
  intro L H x y med best cost ok feasible
  have mid : min s (min x y)≤med ∧ med≤max s (max x y) := by dsimp [med]; omega
  have bound z (lo : L≤z) (hi : z≤H) : cost best≤cost z ∧ (cost best=cost z ↔ z=best) := by
    have p := penalty s x y best; have q := penalty s x y z
    let l := min s (min x y); let h := max s (max x y)
    change cost best=h-l+|best-med|+2*max (l-best) 0+2*max (best-h) 0 at p
    change cost z=h-l+|z-med|+2*max (l-z) 0+2*max (z-h) 0 at q
    change l≤med ∧ med≤h at mid
    rw [abs_eq_max_neg] at p q; dsimp only [best] at *; omega
  have region z (h : L≤z ∧ z≤H) : (0≤z ∧ z≤n) ∧ (0≤A-z ∧ A-z≤a) ∧ (0≤B-z ∧ B-z≤b) := by
    dsimp only [L,H] at h; omega
  have bestFit := region best (by dsimp only [best]; omega)
  have val z : cost z=|z-s|+|(A-z)-i|+|(B-z)-j| := by
    dsimp only [cost,x,y]; simp only [abs_eq_max_neg]; omega
  constructor
  · refine ⟨_,_,_,_,_,_,⟨(localBill hs bestFit.1).1,(localBill hi bestFit.2.1).1,
        (localBill hj bestFit.2.2).1⟩,?_⟩; rw [val best]; simp only [abs_eq_max_neg]; omega
  · rintro z u v U V w t ⟨p,q,r⟩
    have bz : L≤z ∧ z≤H := by dsimp only [changes] at p q r; dsimp only [L,H]; omega
    have hz := region z bz; obtain ⟨c,k⟩ := bound z bz.1 bz.2
    obtain ⟨c₁,k₁⟩ := (localBill hs hz.1).2 _ _ p
    obtain ⟨c₂,k₂⟩ := (localBill hi hz.2.1).2 _ _ q
    obtain ⟨c₃,k₃⟩ := (localBill hj hz.2.2).2 _ _ r
    rw [val z] at c k
    refine ⟨by linarith only [c,c₁,c₂,c₃],?_⟩
    constructor
    · intro e
      exact ⟨k.mp (by linarith only [e,c,c₁,c₂,c₃]),k₁.mp (by linarith only [e,c,c₁,c₂,c₃]),
        k₂.mp (by linarith only [e,c,c₁,c₂,c₃]),k₃.mp (by linarith only [e,c,c₁,c₂,c₃])⟩
    · rintro ⟨h,h₁,h₂,h₃⟩
      linarith only [k.mpr h,k₁.mpr h₁,k₂.mpr h₂,k₃.mpr h₃]

end MathlibExt.InformationTheory.OverlapBitEditMedian
