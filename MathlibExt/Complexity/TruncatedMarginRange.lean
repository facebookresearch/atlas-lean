/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Which positive entry and failure margins can arise after independent left truncation?**
On times $0,\ldots,n$ consider proposed positive failure and entry histograms $r,c$,
each of total one. Draw independent times from positive full-grid laws, discarding
pairs with entry later than failure. The two conditional margins can equal $r,c$
exactly if every nonempty proper prefix has strictly more entry mass than failure
mass. The inequalities are strict even when the observed tables themselves have no
zero cells. No matched count or retention probability needs to be supplied.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, fixes a positive finite reference law. The sharp
feasibility conditions for two proposed conditional histograms and a construction of independent
untruncated laws are proved here. -/
theorem truncated_margin_range (n : ℕ) (r c : ℕ → ℝ)
    (pr : ∀ i ≤ n, 0 < r i) (pc : ∀ i ≤ n, 0 < c i)
    (ur : (∑ i ∈ range (n + 1), r i) = 1) (uc : (∑ i ∈ range (n + 1), c i) = 1) :
    let S := fun (f : ℕ → ℝ) t => 1-∑ i∈range t,f i
    let G := fun (g : ℕ → ℝ) t => ∑ i∈range (t+1),g i
    let D := fun t => ∑ i∈range t,(c i-r i)
    (∃ (f g : ℕ → ℝ) (Z : ℝ),0<Z ∧ (∀ i≤n,0<f i ∧ 0<g i) ∧
      (∑ i∈range (n+1),f i)=1 ∧ (∑ i∈range (n+1),g i)=1 ∧
      ∀ i≤n,r i=f i*G g i/Z ∧ c i=g i*S f i/Z) ↔ ∀ i<n,0<D (i+1) := by
  intro S G D
  let Y := fun i => D i+c i
  have d0 : D 0=0 := by simp [D]
  have dend : D (n+1)=0 := by dsimp only [D]; rw [sum_sub_distrib,uc,ur,sub_self]
  have dstep i : D (i+1)=Y i-r i := by dsimp only [D,Y]; rw [sum_range_succ]; ring
  have gs g i : G g (i+1)=G g i+g (i+1) := sum_range_succ ..
  have ss f i : S f (i+1)=S f i-f i := by dsimp only [S]; rw [sum_range_succ]; ring
  constructor
  · rintro ⟨f,g,Z,pz,pos,mf,_,h⟩
    have eq i (hi : i≤n) : D (i+1)=S f (i+1)*G g i/Z := by
      induction i with
      | zero => rw [dstep,ss]; dsimp only [Y]; rw [d0,zero_add,(h 0 hi).1,(h 0 hi).2]
                simp [G,S]; ring
      | succ i ih =>
        rw [dstep,ss,gs]; dsimp only [Y]; rw [ih (by omega),(h _ hi).1,(h _ hi).2,gs]; ring
    intro i hi; rw [eq i hi.le]; apply div_pos _ pz; apply mul_pos
    · have e := sum_range_add_sum_Ico f (show i+1≤n+1 by omega)
      dsimp only [S]; rw [←mf,←e,add_sub_cancel_left]; apply sum_pos _ ⟨n,mem_Ico.mpr ⟨hi,by omega⟩⟩
      intro j hj; exact (pos j (by have := (mem_Ico.mp hj).2; omega)).1
    · apply sum_pos _ ⟨i,mem_range.mpr (by omega)⟩; intro j hj
      exact (pos j (by have := mem_range.mp hj; omega)).2
  · intro positive
    have dn i (hi : i≤n) : 0≤D i := by cases i with
      | zero => rw [d0]
      | succ i => exact (positive i (by omega)).le
    have py i (hi : i≤n) : 0<Y i := add_pos_of_nonneg_of_pos (dn _ hi) (pc _ hi)
    let s : ℕ → ℝ := fun j => ∏ i∈range j,(D (i+1)/Y i)
    have s0 : s 0=1 := by simp [s]
    have st i : s (i+1)=s i*(D (i+1)/Y i) := prod_range_succ ..
    have ps i (hi : i≤n) : 0<s i := by
      apply prod_pos; intro k hk; have lt := mem_range.mp hk
      exact div_pos (positive k (by omega)) (py k (by omega))
    let f := fun i => s i*r i/Y i; let v := fun i => c i/s i
    have pv i (hi : i≤n) : 0<v i := div_pos (pc _ hi) (ps _ hi)
    let B := ∑ i∈range (n+1),v i
    have pb : 0<B := sum_pos (fun i hi => pv i (by have := mem_range.mp hi; omega))
      ⟨0,mem_range.mpr (by omega)⟩
    have dec i (hi : i≤n) : s (i+1)=s i-f i := by
      dsimp only [f]; rw [st,dstep]; field_simp [(py _ hi).ne']
    have surv i (hi : i≤n+1) : S f i=s i := by
      induction i with
      | zero => simp [S,s]
      | succ i ih => rw [ss,ih (by omega),dec _ (by omega)]
    have normF := surv (n+1) le_rfl; rw [st,dend,zero_div,mul_zero] at normF
    have risk i (hi : i≤n) : s i*G v i=Y i := by
      induction i with
      | zero => dsimp only [Y]; rw [d0,s0,zero_add,one_mul]; simp [G,v,s0]
      | succ i ih =>
        have eq : s (i+1)*G v i=D (i+1) := by
          rw [st]; field_simp [(py i (by omega)).ne']; linear_combination D (i+1)*ih (by omega)
        rw [gs,mul_add,eq]; dsimp only [v,Y]; field_simp [(ps _ hi).ne']
    let Z := 1/B; let g := fun i => v i*Z; have pz : 0<Z := one_div_pos.mpr pb
    have scale i : G g i=G v i*Z := by dsimp only [G,g]; rw [sum_mul]
    refine ⟨f,g,Z,pz,fun i hi => ⟨div_pos (mul_pos (ps _ hi) (pr _ hi)) (py _ hi),
      mul_pos (pv _ hi) pz⟩,?_,?_,fun i hi => ?_⟩
    · dsimp only [S] at normF; linarith only [normF]
    · dsimp only [g]; rw [←sum_mul]; exact mul_one_div_cancel pb.ne'
    · rw [scale,surv _ (by omega)]; constructor
      · dsimp only [f]; field_simp [pz.ne',(py _ hi).ne']
        linear_combination -(r i)*risk i hi
      · dsimp only [g,v]; field_simp [pz.ne',(ps _ hi).ne']

end MathlibExt.Probability
