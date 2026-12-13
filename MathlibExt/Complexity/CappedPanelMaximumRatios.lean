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
open Finset
open scoped BigOperators

/-- **Two relative capped-maximum curves identify the individual tail without its scale.**
For any nonnegative integer $N$, at each positive integer cap through $N+1$, divide the expected
capped maximum of two iid counts and of three iid counts by the unreported expected capped
single count. The survival sequence up to that cap is determined if every inspected tail is
strictly positive. The algebraic conclusion allows any nonnegative real sequences positive
through index $N$ and does not require monotonicity. Even two genuine laws with support in
$\{1,2\}$ can agree on every capped pair ratio while disagreeing on the triple ratio.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, gives the finite product law for independent
sampling. The relative capped-maximum inverse is proved here. -/
theorem capped_panel_maximum_ratios (N : ℕ) (s t : ℕ → ℝ) (ns : ∀ i, 0 ≤ s i)
    (nt : ∀ i, 0 ≤ t i) (ps : ∀ i ≤ N, 0 < s i) (pt : ∀ i ≤ N, 0 < t i) :
    let M := fun (f : ℕ → ℝ) n (j : ℕ) => ∑ i∈range (n+1),(f i)^j
    let R := fun f n => (2-M f n 2/M f n 1,3-3*(M f n 2/M f n 1)+M f n 3/M f n 1)
    ((∀ n≤N,R s n=R t n) ↔ ∀ n≤N,s n=t n) ∧
      (let f := fun i : ℕ => if i=0 then (1:ℝ) else if i=1 then 1/2 else 0
       let g := fun i : ℕ => if i=0 then (1:ℝ) else if i=1 then 1/3 else 0
       (∀ n,(R f n).1=(R g n).1) ∧ (R f 1).2≠(R g 1).2) := by
  intro M R
  have mass f (nn : ∀ i,0≤f i) (pp : 0<f 0) n : 0<M f n 1 := by
    simpa only [M,pow_one] using (sum_pos' (fun i _ => nn i)
      ⟨0,mem_range.mpr (Nat.succ_pos n),pp⟩ : 0<∑ i∈range (n+1),f i)
  have spread f (nn : ∀ i,0≤f i) (pp : 0<f 0) n (r u : ℝ)
      (a : M f n 2=r*M f n 1) (b : M f n 3=u*M f n 1) : r^2≤u := by
    have z := sum_nonneg (s := range (n+1)) fun i _ => mul_nonneg (nn i) (sq_nonneg (f i-r))
    have e i : f i*(f i-r)^2=(f i)^3-(2*r)*(f i)^2+r^2*(f i)^1 := by ring
    simp_rw [e] at z; rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum] at z
    change 0≤M f n 3-2*r*M f n 2+r^2*M f n 1 at z; rw [a,b] at z
    exact le_of_not_gt fun lt => by nlinarith only [z,mul_pos (sub_pos.mpr lt) (mass _ nn pp n)]
  constructor
  · constructor
    · intro obs n; induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro hn; let r := M s n 2/M s n 1; let u := M s n 3/M s n 1
        have eq := obs n hn; simp only [R,Prod.mk.injEq] at eq
        have er : r=M t n 2/M t n 1 := by dsimp only [r]; linarith only [eq.1]
        have eu : u=M t n 3/M t n 1 := by dsimp only [u]; linarith only [eq.1,eq.2]
        have a := div_mul_cancel₀ (M s n 2) (mass _ ns (ps 0 (Nat.zero_le N)) n).ne'
        have b := div_mul_cancel₀ (M s n 3) (mass _ ns (ps 0 (Nat.zero_le N)) n).ne'
        change r*M s n 1=M s n 2 at a; change u*M s n 1=M s n 3 at b
        have A := (eq_div_iff (mass _ nt (pt 0 (Nat.zero_le N)) n).ne').mp er
        have B := (eq_div_iff (mass _ nt (pt 0 (Nat.zero_le N)) n).ne').mp eu
        have ex j : M s n j-M t n j=(s n)^j-(t n)^j := by
          have first : (∑ i∈range n,(s i)^j)=∑ i∈range n,(t i)^j := sum_congr rfl (fun i hi => by
            rw [ih i (mem_range.mp hi) ((mem_range.mp hi).le.trans hn)])
          dsimp only [M]; rw [sum_range_succ,sum_range_succ,first]; ring
        have f := ex 1; simp only [pow_one] at f
        have e1 : (s n-t n)*(s n+t n-r)=0 := by linear_combination -(ex 2)-a+A+r*f
        have e2 : (s n-t n)*((s n)^2+s n*t n+(t n)^2-u)=0 := by linear_combination -(ex 3)-b+B+u*f
        by_contra ne; have z := sub_ne_zero.mpr ne
        have v := (mul_eq_zero.mp e1).resolve_left z; have V := (mul_eq_zero.mp e2).resolve_left z
        have var := spread _ ns (ps 0 (Nat.zero_le N)) n r u a.symm b.symm
        have sq : r^2=(s n+t n)^2 := by rw [sub_eq_zero.mp v]
        nlinarith only [sq,var,V,mul_pos (ps n hn) (pt n hn)]
    · intro h n hn; have e j : M s n j=M t n j := sum_congr rfl fun i hi => by
        rw [h _ (by have := mem_range.mp hi; omega)]
      dsimp only [R]; rw [e 1,e 2,e 3]
  · intro f g; have tail (v : ℝ) j n (hj : 0<j) :
        M (fun i => if i=0 then (1:ℝ) else if i=1 then v else 0) (n+1) j=1+v^j := by
      induction n with
      | zero => simp [M,sum_range_succ]
      | succ n ih =>
        dsimp only [M] at ih ⊢; rw [sum_range_succ _ (n+1+1),ih]; simp [hj.ne']
    refine ⟨fun n => ?_,by norm_num [R,M,f,g,sum_range_succ]⟩
    cases n with
    | zero => norm_num [R,M,f,g]
    | succ n => dsimp only [R,f,g]; rw [tail _ 2 n (by decide),tail _ 1 n (by decide),
          tail _ 2 n (by decide),tail _ 1 n (by decide)]; norm_num

end MathlibExt.Probability
