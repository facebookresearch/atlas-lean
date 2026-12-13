/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset

/-- **The half-shift cut schedule loses optimality exactly half a slot below its separation.**
Two cuts must each visit every slot of a $2b$-slot line once, $b\ge1$. Their pairing is
any permutation. Minimize the sum of squared deviations of their absolute separations from
a real target $t$. Pairing corresponding slots of the two halves is optimal exactly when
$t\ge b-1/2$. Above the threshold it is uniquely optimal, even when the target exceeds
$b$. At the threshold every co-optimum differs from the half shift only at endpoints:
each cut either gets its usual partner or crosses to the other endpoint of its own half.
This is also sufficient for a permutation to tie. The regression checks actual slot
pairings at and around the boundary, including a nonoptimal interior rearrangement.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, provides the finite-coordinate sampling
convention. The sharp lag threshold and boundary-only optimal rearrangements are derived here. -/
theorem half_shift_cut_threshold (m : ℕ) (t : ℝ) :
    let b := m+1
    let I := Fin (m+1) × Bool
    let loc := fun i : I => i.1.val+(if i.2 then b else 0)
    let dist := fun i j => (loc i-loc j)+(loc j-loc i)
    let turn : I ≃ I := Equiv.prodCongr (Equiv.refl _) ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩
    let bill := fun (e : I ≃ I) => ∑ i,((dist i (e i):ℝ)-t)^2
    let edge := fun (i j : I) => i.2=j.2 ∧ (i.1.val=0 ∧ j.1.val=m ∨ i.1.val=m ∧ j.1.val=0)
    ((∀ e,bill turn≤bill e) ↔ (b:ℝ)-1/2≤t) ∧
      ((b:ℝ)-1/2<t → ∀ e,bill e=bill turn ↔ e=turn) ∧
      (t=(b:ℝ)-1/2 → ∀ e,bill e=bill turn ↔ ∀ i,e i=turn i ∨ edge i (e i)) := by
  classical
  intro b I loc dist turn bill edge
  let rad := fun i : I => if i.2 then 2*i.1.val+1 else 2*m+1-2*i.1.val
  let level := fun i : I => if i.2 then m-i.1.val else i.1.val
  have flip (i : I) : turn i=(i.1,!i.2) := rfl
  have tri (i j : I) : 2*dist i j≤rad i+rad j := by
    obtain ⟨i,s⟩ := i; obtain ⟨j,h⟩ := j; have pi := i.isLt; have pj := j.isLt
    cases s <;> cases h <;> dsimp [rad,dist,loc,b] <;> omega
  have common (i : I) : dist i (turn i)=b := by
    obtain ⟨i,s⟩ := i; rw [flip]; cases s <;> dsimp [dist,loc,b] <;> omega
  have flat (i : I) : rad i+rad (turn i)=2*b := by
    obtain ⟨i,s⟩ := i; have h := i.isLt; rw [flip]; cases s <;> dsimp [rad,b] <;> omega
  have D (e : I ≃ I) : ∑ i,(dist i (e i):ℝ)≤∑ _i : I,(b:ℝ) := by
    have U (f : I ≃ I) : (∑ i,(rad i+rad (f i)))=2*(∑ i,rad i) := by
      rw [sum_add_distrib,Equiv.sum_comp f rad,two_mul]
    have z : (∑ i,(rad i+rad (turn i)))=∑ _i : I,2*b := sum_congr rfl fun i _ => flat i
    rw [U,←mul_sum] at z
    have a : (∑ i,2*dist i (e i))≤∑ i,(rad i+rad (e i)) := sum_le_sum fun i _ => tri i (e i)
    rw [U,←mul_sum,z] at a
    exact_mod_cast (show (∑ i,dist i (e i))≤∑ _i : I,b by omega)
  let d := fun (e : I ≃ I) i => dist i (e i)
  let deficit := fun (e : I ≃ I) => ∑ i,((b:ℝ)-d e i)
  let penalty := fun (n : ℕ) => ((n:ℝ)-b)*((n:ℝ)-b+1)
  have dd e : 0≤deficit e := by
    dsimp only [deficit,d]; rw [sum_sub_distrib]; exact sub_nonneg.mpr (D e)
  have pn n : 0≤penalty n := by
    rcases le_or_gt b n with h|h
    · have l : (b:ℝ)≤n := by exact_mod_cast h
      dsimp only [penalty]; exact mul_nonneg (sub_nonneg.mpr l) (by linarith)
    · have l : (n:ℝ)+1≤b := by exact_mod_cast h
      dsimp only [penalty]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have vanish n : penalty n=0 ↔ n=b ∨ n+1=b := by
    dsimp only [penalty]; rw [mul_eq_zero,sub_eq_zero]; constructor
    · rintro (z|z); · exact Or.inl (by exact_mod_cast z)
      exact Or.inr (by exact_mod_cast (show (n:ℝ)+1=b by linarith only [z]))
    · rintro (rfl|h); · exact Or.inl rfl
      have z : (n:ℝ)+1=b := by exact_mod_cast h
      right; linarith only [z]
  let sumP := fun (e : I ≃ I) => ∑ i,penalty (d e i)
  have gap e : bill e-bill turn=sumP e+(2*t-2*b+1)*deficit e := by
    dsimp only [bill,sumP,deficit,d]; simp_rw [common]
    rw [←sum_sub_distrib,mul_sum,←sum_add_distrib]
    apply sum_congr rfl; intro i _; dsimp only [penalty]; ring
  have nonneg e : 0≤sumP e := sum_nonneg fun i _ => pn _
  have zero e : sumP e=0 ↔ ∀ i,d e i=b ∨ d e i+1=b := by
    constructor
    · intro eq i
      have z := (sum_eq_zero_iff_of_nonneg (fun j (_ : j∈univ) => pn (d e j))).mp eq
      exact (vanish _).mp (z i (mem_univ i))
    · intro h; exact sum_eq_zero fun i _ => (vanish _).mpr (h i)
  have correspond (i j : I) : j=turn i ↔ j.1.val=i.1.val ∧ j.2= !i.2 := by
    rw [flip]; exact Prod.ext_iff.trans (and_congr_left fun _ => Fin.ext_iff)
  have mate (i j : I) : dist i j=b ↔ j=turn i := by
    rw [correspond]; obtain ⟨i,s⟩ := i; obtain ⟨j,h⟩ := j; have pi := i.isLt; have pj := j.isLt
    cases s <;> cases h <;> simp [dist,loc,b] <;> omega
  have good e (h : (b:ℝ)-1/2≤t) : bill turn≤bill e := by
    linarith only [gap e,nonneg e,mul_nonneg (by linarith only [h] : 0≤2*t-2*b+1) (dd e)]
  have atEdge (i j : I) (h : dist i j=b ∨ dist i j+1=b) : level (turn j)≤level i ∧
      (level (turn j)=level i → j=turn i ∨ edge i j) := by
    rw [correspond,flip]; obtain ⟨i,s⟩ := i; obtain ⟨j,c⟩ := j
    have pi := i.isLt; have pj := j.isLt
    cases s <;> cases c <;> dsimp [level,edge,loc,dist,b] at h ⊢ <;>
      simp only [Bool.not_true,Bool.not_false,Bool.true_eq_false,Bool.false_eq_true,
        true_and,false_and,and_true,and_false,false_or,or_false] <;> omega
  have edgeD (i j : I) (h : edge i j) : dist i j+1=b := by
    obtain ⟨i,s⟩ := i; obtain ⟨j,c⟩ := j; have pi := i.isLt; have pj := j.isLt
    cases s <;> cases c <;> dsimp [edge,dist,loc,b] at h ⊢ <;>
      simp only [Bool.true_eq_false,Bool.false_eq_true,true_and,false_and] at h <;> omega
  refine ⟨⟨?_,fun h e => good e h⟩,?_,?_⟩
  · intro best; by_contra! lt
    let x : I := (0,false); let y : I := (Fin.last m,true)
    let e := (Equiv.swap x y).trans turn
    have dx : dist x (e x)=m := by
      change dist x (turn (Equiv.swap x y x))=m; rw [Equiv.swap_apply_left,flip]
      change (0-m)+(m-0)=m; omega
    have dy : dist y (e y)=m := by
      change dist y (turn (Equiv.swap x y y))=m; rw [Equiv.swap_apply_right,flip]
      change ((m+b)-(0+b))+((0+b)-(m+b))=m; omega
    have changeCost : ((m:ℝ)-t)^2<((b:ℝ)-t)^2 := by
      have inc : (b:ℝ)=(m:ℝ)+1 := by dsimp only [b]; push_cast; rfl
      rw [inc] at lt ⊢; nlinarith only [lt]
    have weak i : ((dist i (e i):ℝ)-t)^2≤((b:ℝ)-t)^2 := by
      by_cases left : i=x; · rw [left,dx]; exact changeCost.le
      by_cases right : i=y; · rw [right,dy]; exact changeCost.le
      change ((dist i (turn (Equiv.swap x y i)):ℝ)-t)^2≤_
      rw [Equiv.swap_apply_of_ne_of_ne left right,common]
    have strict : ((dist x (e x):ℝ)-t)^2<((b:ℝ)-t)^2 := by rw [dx]; exact changeCost
    have sum := sum_lt_sum (fun i _ => weak i) ⟨x,mem_univ x,strict⟩
    have old := best e; dsimp only [bill] at old; simp_rw [common] at old; exact sum.not_ge old
  · intro high e; constructor
    · intro h; have coef : 0<2*t-2*b+1 := by linarith only [high]
      have z : sumP e=0 := by linarith only [gap e,h,nonneg e,mul_nonneg coef.le (dd e)]
      have de : deficit e=0 := by
        by_contra! v; nlinarith only [gap e,h,z,mul_pos coef (lt_of_le_of_ne (dd e) (Ne.symm v))]
      have win i := (zero e).mp z i
      have all i : 0≤(b:ℝ)-d e i := by
        apply sub_nonneg.mpr; exact_mod_cast (show d e i≤b by rcases win i with v|v <;> omega)
      apply Equiv.ext; intro i; apply (mate i _).mp
      have q := (sum_eq_zero_iff_of_nonneg (fun j _ => all j)).mp de i (mem_univ i)
      exact_mod_cast (sub_eq_zero.mp q).symm
    · rintro rfl; rfl
  · intro tie e; have eq : bill e-bill turn=sumP e := by rw [gap,tie]; ring
    constructor
    · intro h; have win := (zero e).mp (by linarith only [h,eq])
      have point i := atEdge i (e i) (win i)
      have l : (∑ i,level (turn (e i)))=∑ i,level i :=
        (Equiv.sum_comp e (fun j => level (turn j))).trans (Equiv.sum_comp turn level)
      have v := (sum_eq_sum_iff_of_le (fun i (_ : i∈univ) => (point i).1)).mp l
      exact fun i => (point i).2 (v i (mem_univ i))
    · intro h; have z := (zero e).mpr fun i => (h i).imp ((mate i _).mpr) (edgeD i _)
      linarith only [eq,z]

end MathlibExt.Probability
