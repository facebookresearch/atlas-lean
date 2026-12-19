/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **The collision-maximizing three-name coupling changes type at trace three fifths.**
Draw a uniform name and apply a random permutation of three names to get its partner.
Both marginals are uniform. Suppose three times the probability of an unchanged name is
$s$ with $0<s<1$. Compare the chance that two independent draws of the entire ordered
pair coincide. Multiplying this chance by nine, its sharp upper bound is three minus
the smaller of $4s(1-s)$ and $2s(1-s/3)$. Every maximizer uses one three-cycle. Below
$s=3/5$ its other component is the identity; above it the other is a single transposition.
At equality both types work, but genuinely mixing the two types is strictly worse. The
identity has weight $s/3$ when used and the transposition has weight $s$ when used.
The regression counts identical ordered pairs rather than comparing the bound formulas.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, gives independent finite-coordinate sampling.
The sharp fixed-trace collision maximum and its support switch are derived here. -/
theorem three_name_collision_trace_switch (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
    let law := fun i a b c u v : ℝ =>
      0 ≤ i ∧ 0≤a ∧ 0≤b ∧ 0≤c ∧ 0≤u ∧ 0≤v ∧ i+a+b+c+u+v=1 ∧ 3*i+a+b+c=s
    let col := fun i a b c u v : ℝ =>
      (i+c)^2+(a+u)^2+(b+v)^2+(a+v)^2+(i+b)^2+(c+u)^2+(b+u)^2+(c+v)^2+(i+a)^2
    let U := 3-min (4*s*(1-s)) (2*s*(1-s/3))
    (∀ i a b c u v,law i a b c u v → col i a b c u v≤U ∧
      (col i a b c u v=U ↔ a*b+a*c+b*c=0 ∧ u*v=0 ∧
        ((i=0 ∧ 3/5≤s) ∨ (3*i=s ∧ s≤3/5)))) ∧
      (∃ i a b c u v,law i a b c u v ∧ col i a b c u v=U) := by
  intro law col U
  let L := 4*s*(1-s); let R := 2*s*(1-s/3)
  have cmp : L≤R ↔ 3/5≤s := by
    constructor <;> intro e
    · by_contra! h; dsimp only [L,R] at e; nlinarith only [e,mul_pos hs.1 (sub_pos.mpr h)]
    · dsimp only [L,R]; nlinarith only [mul_nonneg hs.1.le (sub_nonneg.mpr e)]
  have rev : R≤L ↔ s≤3/5 := by
    constructor <;> intro e
    · by_contra! h; dsimp only [L,R] at e; nlinarith only [e,mul_pos hs.1 (sub_pos.mpr h)]
    · dsimp only [L,R]; nlinarith only [mul_nonneg hs.1.le (sub_nonneg.mpr e)]
  have rule i a b c u v (ok : law i a b c u v) : min L R≤3-col i a b c u v ∧
      (3-col i a b c u v=min L R ↔ a*b+a*c+b*c=0 ∧ u*v=0 ∧
        ((i=0 ∧ 3/5≤s) ∨ (3*i=s ∧ s≤3/5))) := by
    obtain ⟨pi,pa,pb,pc,pu,pv,norm,tr⟩ := ok
    let h := s-3*i
    have ph : 0≤h := by dsimp only [h]; linarith only [pa,pb,pc,tr]
    let Q := a*b+a*c+b*c; have pq : 0≤Q := by dsimp only [Q]; positivity
    have excess := mul_nonneg pu pv
    let e := 3-col i a b c u v
    have key : s*e=h*L+3*i*R+8*s*i*h+6*s*(Q+u*v) := by
      dsimp only [e,col,h,Q,L,R]; have vc : v=1-i-a-b-c-u := by linarith only [norm]
      have cc : c=s-3*i-a-b := by linarith only [tr]
      rw [vc,cc]; ring
    have poserr := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤8) hs.1.le) pi) ph
    have logerr := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤6) hs.1.le) (add_nonneg pq excess)
    have wt : h+3*i=s := by dsimp only [h]; ring
    have bound : min L R≤e := by
      apply (mul_le_mul_iff_right₀ hs.1).mp
      nlinarith only [key,wt,mul_nonneg ph (sub_nonneg.mpr (min_le_left L R)),
        mul_nonneg pi (sub_nonneg.mpr (min_le_right L R)),poserr,logerr,
        show (h+3*i)*min L R=s*min L R by rw [wt]]
    have eq : e=min L R ↔ Q=0 ∧ u*v=0 ∧ ((i=0 ∧ 3/5≤s) ∨ (3*i=s ∧ s≤3/5)) := by
      constructor
      · intro same; rw [same] at key
        have data : 8*s*i*h+6*s*(Q+u*v)≤0 := by
          nlinarith only [key,mul_nonneg ph (sub_nonneg.mpr (min_le_left L R)),
            mul_nonneg pi (sub_nonneg.mpr (min_le_right L R)),
            show (h+3*i)*min L R=s*min L R by rw [wt]]
        have z : i*h=0 := by
          apply mul_left_cancel₀ (mul_pos (by norm_num : (0:ℝ)<8) hs.1).ne'
          nlinarith only [data,poserr,logerr]
        have q0 : Q+u*v=0 := by
          apply mul_left_cancel₀ (mul_pos (by norm_num : (0:ℝ)<6) hs.1).ne'
          nlinarith only [data,poserr,logerr]
        refine ⟨by linarith only [q0,pq,excess],by linarith only [q0,pq,excess],?_⟩
        rw [q0,mul_zero,add_zero] at key
        rcases mul_eq_zero.mp z with iz|hz
        · rw [iz] at key wt; have a : h=s := by linarith only [wt]
          have side : min L R=L := by
            apply mul_left_cancel₀ hs.1.ne'
            rw [a] at key; linarith only [key]
          exact Or.inl ⟨iz,cmp.mp (side ▸ min_le_right L R)⟩
        · rw [hz] at key wt; have i3 : 3*i=s := by linarith only [wt]
          have side : min L R=R := by
            apply mul_left_cancel₀ hs.1.ne'
            nlinarith only [key,show (3*i)*R=s*R by rw [i3]]
          exact Or.inr ⟨i3,rev.mp (side ▸ min_le_left L R)⟩
      · rintro ⟨q0,uv,ends⟩; rw [q0,uv,zero_add,mul_zero,add_zero] at key
        rcases ends with ⟨iz,side⟩|⟨last,side⟩
        · rw [min_eq_left (cmp.mpr side)]; apply mul_left_cancel₀ hs.1.ne'
          have a : h=s := by dsimp only [h]; rw [iz]; ring
          rw [iz,a] at key; linarith only [key]
        · rw [min_eq_right (rev.mpr side)]; apply mul_left_cancel₀ hs.1.ne'
          have a : h=0 := by dsimp only [h]; rw [last,sub_self]
          rw [a,last] at key; linarith only [key]
    exact And.intro bound eq
  constructor
  · intro i a b c u v ok; obtain ⟨le,eq⟩ := rule i a b c u v ok
    change min L R≤3-col i a b c u v at le; change col i a b c u v≤3-min L R ∧ _
    refine ⟨by linarith,?_⟩
    exact (show col i a b c u v=3-min L R ↔ 3-col i a b c u v=min L R by
      constructor <;> intro e <;> linarith only [e]).trans eq
  · rcases le_total s (3/5) with le|le
    · refine ⟨s/3,0,0,0,1-s/3,0,?_,?_⟩
      · dsimp only [law]; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith only [hs.1,hs.2]
      · dsimp only [U]; change _=3-min L R; rw [min_eq_right (rev.mpr le)]; dsimp only [col,R]; ring
    · refine ⟨0,s,0,0,1-s,0,?_,?_⟩
      · dsimp only [law]; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith only [hs.1,hs.2]
      · dsimp only [U]; change _=3-min L R; rw [min_eq_left (cmp.mpr le)]; dsimp only [col,L]; ring

end MathlibExt.Probability
