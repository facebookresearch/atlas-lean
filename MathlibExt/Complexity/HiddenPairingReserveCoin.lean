/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset

private def bid (i : ℕ) : ℝ := 2*(i:ℝ)+1
private noncomputable def pay (r x y : ℝ) := if max x y<r then 0 else max r (min x y)
private noncomputable def flag (r x : ℝ) := if r≤x then (1:ℝ) else 0
private def short (r x : ℝ) := max 0 (r-x)
private noncomputable def shortHi (r u x : ℝ) := if r≤x then short u x else 0

private theorem gridSum (k b : ℕ) : (∑ i∈range b,bid (k+i))=(b:ℝ)*(2*k+b) := by
  induction b with
  | zero => simp
  | succ b ih => rw [sum_range_succ,ih]; dsimp only [bid]; push_cast; ring

private theorem upperPure (N : ℕ) (r : ℝ) : ∃ π : ℕ → ℕ,
    (∀ f : ℕ → ℝ,(∑ i∈range N,f (π i))=∑ i∈range N,f i) ∧
    (∑ i∈range N,pay r (bid i) (bid (π i)))≤2*(N:ℝ)^2/3+1/2 := by
  classical
  have existsK : ∃ j : ℕ,r≤bid j := by
    obtain ⟨j,h⟩ := exists_nat_gt r; exact ⟨j,by dsimp [bid]; linarith [Nat.cast_nonneg j (α:=ℝ)]⟩
  let k := min N (Nat.find existsK); let b := (N-k)/2; let d := (N-k)%2
  have kn : k≤N := min_le_left ..; have dk : d≤1 := by dsimp [d]; omega
  have sizes : N=k+b+d+b := by dsimp only [b,d]; omega
  have low i (lt : i<k) : bid i<r :=
    lt_of_not_ge (Nat.find_min existsK (lt.trans_le (min_le_right ..)))
  have high i (ki : k ≤ i) (hi : i < N) : r≤bid i := by
    have fk : Nat.find existsK ≤ i := by dsimp only [k] at ki; omega
    have cmp : bid (Nat.find existsK)≤bid i := by dsimp [bid]; gcongr; exact fk
    exact (Nat.find_spec existsK).trans cmp
  let π := fun i => if i<k then i else if i<k+b then i+b+d else if i<k+b+d then i else i-(b+d)
  have blocks (f : ℕ → ℝ) : (∑ i∈range N,f i)=(∑ i∈range k,f i)+(∑ i∈range b,f (k+i))+
      (∑ i∈range d,f (k+b+i))+(∑ i∈range b,f (k+b+d+i)) := by
    rw [sizes,sum_range_add,sum_range_add,sum_range_add]
  have p0 i (h : i<k) : π i=i := by simp [π,h]
  have p1 i (h : i<b) : π (k+i)=k+b+d+i := by dsimp [π]; split_ifs <;> omega
  have p2 i (h : i<d) : π (k+b+i)=k+b+i := by dsimp [π]; split_ifs <;> omega
  have p3 i (h : i<b) : π (k+b+d+i)=k+i := by dsimp [π]; split_ifs <;> omega
  have perm (f : ℕ → ℝ) : (∑ i∈range N,f (π i))=∑ i∈range N,f i := by
    rw [blocks (fun i => f (π i)),blocks f]
    rw [sum_congr rfl (fun i hi => congrArg f (p0 i (mem_range.mp hi))),
      sum_congr rfl (fun i hi => congrArg f (p1 i (mem_range.mp hi))),
      sum_congr rfl (fun i hi => congrArg f (p2 i (mem_range.mp hi))),
      sum_congr rfl (fun i hi => congrArg f (p3 i (mem_range.mp hi)))]; ring
  refine ⟨π,perm,?_⟩; let F := fun i => pay r (bid i) (bid (π i))
  have f0 i (h : i<k) : F i=0 := by simp [F,pay,p0 i h,low i h]
  have f1 i (h : i<b) : F (k+i)=bid (k+i) ∧ F (k+b+d+i)=bid (k+i) := by
    have order : bid (k+i)≤bid (k+b+d+i) := by dsimp only [bid]; gcongr; omega
    have lo := high (k+i) (by omega) (by omega); dsimp only [F,pay]
    rw [p1 i h,p3 i h,min_eq_left order,max_eq_right order,min_eq_right order,max_eq_left order]
    simp [not_lt.mpr (lo.trans order),max_eq_right lo]
  have f2 i (h : i<d) : F (k+b+i)=bid (k+b+i) := by
    have order := high (k+b+i) (by omega) (by omega)
    simp [F,pay,p2 i h,not_lt.mpr order,max_eq_right order]
  rw [blocks F,sum_congr rfl (fun i hi => f0 i (mem_range.mp hi)),
    sum_congr rfl (fun i hi => (f1 i (mem_range.mp hi)).1),
    sum_congr rfl (fun i hi => f2 i (mem_range.mp hi)),
    sum_congr rfl (fun i hi => (f1 i (mem_range.mp hi)).2),gridSum,gridSum]
  simp only [sum_const_zero,zero_add]; have eq : (N:ℝ)=k+b+d+b := by exact_mod_cast sizes
  have small : (d:ℝ)^2≤1 := by
    have : (d:ℝ)≤1 := by exact_mod_cast dk
    exact (sq_le_one_iff₀ (Nat.cast_nonneg _)).mpr this
  push_cast; nlinarith only [sq_nonneg ((k:ℝ)*2-(2*b+d)),small,congrArg (fun x : ℝ => x^2) eq]

private theorem tailSums (N k : ℕ) (le : k ≤ N) :
    (∑ i∈range N,flag (2*k) (bid i))=(N:ℝ)-k ∧
      (∑ i∈range N,short (2*k) (bid i))=(k:ℝ)^2 := by
  have lo i (h : i<k) : bid i<2*k := by
    dsimp only [bid]; have : (i:ℝ)+1≤k := by exact_mod_cast h
    linarith
  have hi j : 2*(k:ℝ)≤bid (k+j) := by
    dsimp only [bid]; push_cast; linarith [Nat.cast_nonneg j (α:=ℝ)]
  have blocks (f : ℕ → ℝ) : (∑ i∈range N,f i)=(∑ i∈range k,f i)+∑ j∈range (N-k),f (k+j) := by
    simpa only [Nat.add_sub_of_le le] using sum_range_add f k (N-k)
  constructor
  · dsimp only [flag]
    rw [blocks,sum_congr rfl (fun i hi => ite_eq_right (lo i (mem_range.mp hi)).not_ge),
      sum_congr rfl (fun i _ => ite_eq_left (hi i))]; simp [Nat.cast_sub le]
  · dsimp only [short]
    rw [blocks,
      sum_congr rfl (fun i hi => max_eq_right (sub_nonneg.mpr (lo i (mem_range.mp hi)).le)),
      sum_congr rfl (fun i _ => max_eq_left (sub_nonpos.mpr (hi i))),sum_sub_distrib]
    have bill : (∑ i∈range k,bid i)=(k:ℝ)^2 := by simpa [pow_two] using gridSum 0 k
    simp [bill]; ring

private theorem ticket (h x y : ℝ) (ph : 0 < h) (px : 0 ≤ x) (py : 0 ≤ y) :
    12*h+13*(20*h)*(flag (20*h) x+flag (20*h) y)-short (12*h) x-short (12*h) y-
      14*(shortHi (20*h) (38*h) x+shortHi (20*h) (38*h) y)≤pay 0 x y+13*pay (20*h) x y := by
  have nn : ¬max x y<0 := not_lt.mpr (px.trans (le_max_left ..))
  dsimp only [pay,shortHi,short,flag]; rw [ite_eq_right nn,max_eq_right (le_min px py)]
  rcases le_total x y with ord|ord <;>
    simp only [min_eq_left ord,min_eq_right ord,max_eq_left ord,max_eq_right ord] <;>
    split_ifs <;> (repeat' first | rw [max_def] | split) <;> linarith

-- The rank-sum condition on `π` holds exactly when `π` permutes `range N` (take indicator
-- functions for `f`); this equivalence is not proved here.
/-- **A coin over two reserves beats every single reserve under hidden bid pairing.**
Let $h$ be a positive integer. Each bidder has the same uniform marginal on the $30h$ midpoint
tickets $1,3,\ldots,60h-1$, the ticket of rank $i<30h$ being $2i+1$. A pairing matches rank $i$
of the first bidder with rank $\pi(i)$ of the second, where $\pi:\mathbb N\to\mathbb N$
satisfies $\sum_{i<30h} f(\pi(i))=\sum_{i<30h} f(i)$ for every real function $f$ on ranks. In
a second-price sale with reserve $r$, a pair pays nothing when both tickets are less than $r$,
and otherwise pays the larger of $r$ and the lower ticket; the revenue is the total over the
$30h$ ranks. Any fixed real reserve admits a pairing whose total revenue is at most
$600h^2+1/2$. But posting reserve zero with probability $1/14$ and $20h$ otherwise gives an
expected total revenue of at least $4210h^2/7$ against *every* pairing. The two bounds are
strictly separated for every such $h$. The pairing may depend on the policy, but not on the
outcome of the reserve coin.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies the reserve coin independent of the
rank ticket. The dependence-robust revenue comparison and its finite-grid bounds are proved
here. -/
theorem hidden_pairing_reserve_coin (m : ℕ) :
    let h := m+1; let N := 30*h; let v := fun i : ℕ => 2*(i:ℝ)+1
    let R := fun r (π : ℕ → ℕ) => ∑ i∈range N,
      if max (v i) (v (π i))<r then 0 else max r (min (v i) (v (π i)))
    let ok := fun π : ℕ → ℕ => ∀ f : ℕ → ℝ,(∑ i∈range N,f (π i))=∑ i∈range N,f i
    (∀ r : ℝ,∃ π,ok π ∧ R r π≤600*(h:ℝ)^2+1/2) ∧
      (600*(h:ℝ)^2+1/2<4210*(h:ℝ)^2/7 ∧ ∀ π,ok π → 4210*(h:ℝ)^2/7≤(R 0 π+13*R (20*h) π)/14) := by
  classical
  intro h N v R ok; refine ⟨?_,?_,?_⟩
  · intro r; obtain ⟨π,perm,upper⟩ := upperPure N r; refine ⟨π,perm,?_⟩
    change (∑ i∈range N,pay r (bid i) (bid (π i)))≤_
    dsimp only [N] at upper ⊢; push_cast at upper; linarith only [upper]
  · have hp : (1:ℝ)≤h := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
    nlinarith only [sq_nonneg ((h:ℝ)-1),hp]
  · intro π perm
    have at6 := tailSums N (6*h) (by dsimp [N]; omega)
    have at10 := tailSums N (10*h) (by dsimp [N]; omega)
    have at19 := tailSums N (19*h) (by dsimp [N]; omega)
    let r := 20*(h:ℝ); let l := 12*(h:ℝ); let u := 38*(h:ℝ)
    have hp : (0:ℝ)<h := by exact_mod_cast Nat.zero_lt_succ m
    dsimp only [N] at at6 at10 at19; push_cast at at6 at10 at19
    have ss : (∑ i∈range N,short l (bid i))=36*(h:ℝ)^2 := by
      rw [show l=2*(6*(h:ℝ)) by dsimp [l]; ring,at6.2]; ring
    have flags : (∑ i∈range N,flag r (bid i))=20*(h:ℝ) := by
      rw [show r=2*(10*(h:ℝ)) by dsimp [r]; ring,at10.1]; ring
    have diff (x : ℝ) : shortHi r u x=short u x-short r x-(u-r)*(1-flag r x) := by
      dsimp only [shortHi,short,flag,r,u]
      split_ifs <;> (repeat' first | rw [max_def] | split) <;> linarith
    have hi : (∑ i∈range N,shortHi r u (bid i))=81*(h:ℝ)^2 := by
      simp_rw [diff]; rw [sum_sub_distrib,sum_sub_distrib,←mul_sum,sum_sub_distrib,flags]
      have Ru : u=2*(19*(h:ℝ)) := by dsimp [u]; ring
      have Rr : r=2*(10*(h:ℝ)) := by dsimp [r]; ring
      rw [Ru,Rr,at19.2,at10.2]; simp only [sum_const,card_range,nsmul_eq_mul,N]; push_cast; ring
    have bound := sum_le_sum (s:=range N) (fun i _ => ticket (h:ℝ) (bid i) (bid (π i)) hp
      (by dsimp [bid]; positivity) (by dsimp [bid]; positivity))
    change (∑ i∈range N,(l+13*r*(flag r (bid i)+flag r (bid (π i)))-short l (bid i)-
      short l (bid (π i))-14*(shortHi r u (bid i)+shortHi r u (bid (π i)))))≤_ at bound
    simp only [sum_sub_distrib,sum_add_distrib,←mul_sum] at bound
    rw [perm (fun i => flag r (bid i)),
      perm (fun i => short l (bid i)),perm (fun i => shortHi r u (bid i)),ss,flags,hi] at bound
    change _≤(∑ i∈range N,pay 0 (bid i) (bid (π i)))+
      13*(∑ i∈range N,pay r (bid i) (bid (π i))) at bound
    simp only [sum_const,card_range,nsmul_eq_mul,N,l,r] at bound; push_cast at bound
    change 4210*(h:ℝ)^2/7≤((∑ i∈range (30*h),pay 0 (bid i) (bid (π i)))+
      13*(∑ i∈range (30*h),pay (20*(h:ℝ)) (bid i) (bid (π i))))/14
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<14)).mpr; linarith only [bound]

end MathlibExt.Probability
