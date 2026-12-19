/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# A sharp bound for cyclic stay-or-advance sequences

Reading (not stated by any declaration here): take a doubly stochastic $N\times N$ matrix
describing how a reporter maps a uniform input phase on a cycle of $N=2n+3$ phases to an
output phase, with diagonal $s_i$ and one-step entries $a_{i+1}$ (indices mod $N$), labelled
so that the cycle starts just after a least-used one-step edge. Then $E/N$ is the chance of
a report other than staying or advancing one step, and $L(t)/N$ is the total variation
distance between its joint input/output law and that of the reporter that stays with
chance $1-t$ and advances with chance $t$ at every phase. The sequences attaining the
bound come from the mixture, with weight $z$, of the identity and the permutation that
rotates the first $n+2$ phases cyclically and fixes the rest.
-/

@[expose] public section
namespace MathlibExt.Probability
open Finset Set

/-- **A sharp $(n+2)$ bound for cyclic stay-or-advance sequences.**
For $n\in\mathbb N$ put $N=2n+3$. Let $s,a:\mathbb N\to\mathbb R$ satisfy $a_N=a_0$,
$a_0\le a_i$ for all $i\le N$, and, for every $i<N$, $s_i\ge0$, $a_{i+1}\ge0$,
$s_i+a_{i+1}\le1$ and $s_i+a_i\le1$. Put $E=\sum_{i<N}(1-s_i-a_{i+1})$ and
$L(t)=\sum_{i<N}\bigl(1-\min(s_i,1-t)-\min(a_{i+1},t)\bigr)$. Then $L(t)\le(n+2)E$ for some
$t\in[0,1]$. The constant is attained: for every $z\in[0,1]$, the sequences with $s_i=1-z$
for $i\le n+1$, $s_i=1$ otherwise, $a_i=z$ for $1\le i\le n+1$ and $a_i=0$ otherwise satisfy
these hypotheses, have $E=z$, and $\min_{t\in[0,1]}L(t)=(n+2)z$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, gives the finite probability setting of the
reading in the module docstring; the declaration uses no probability space, and the
inequality and its sharpness are proved here. -/
theorem rare_cyclic_misroute (n : ℕ) :
    let h := n+1; let N := 2*h+1
    let ok := fun (s a : ℕ → ℝ) => a N=a 0 ∧ (∀ i≤N,a 0≤a i) ∧
      (∀ i<N,0≤s i ∧ 0≤a (i+1) ∧ s i+a (i+1)≤1 ∧ s i+a i≤1)
    let E := fun (s a : ℕ → ℝ) => ∑ i∈range N,(1-s i-a (i+1))
    let L := fun (s a : ℕ → ℝ) t => ∑ i∈range N,(1-min (s i) (1-t)-min (a (i+1)) t)
    (∀ s a,ok s a → ∃ t∈Icc (0:ℝ) 1,L s a t≤(h+1:ℝ)*E s a) ∧
      ∀ z∈Icc (0:ℝ) 1,let s := fun i : ℕ => if i≤h then 1-z else 1
        let a := fun i : ℕ => if 0 < i ∧ i ≤ h then z else 0
        ok s a ∧ E s a=z ∧ IsLeast (L s a '' Icc 0 1) ((h+1:ℝ)*z) := by
  classical
  intro h N ok E L; have h0 : 0<h := Nat.zero_lt_succ _; have hn : h<N := by dsimp [N]; omega
  have N0 : 0<N := by omega
  constructor
  · intro s a legal; obtain ⟨wrap,low,box⟩ := legal
    let d := fun i => 1-s i-a i; let e := fun i => 1-s i-a (i+1)
    have pd i (hi : i<N) : 0≤d i := by dsimp only [d]; linarith [(box i hi).2.2.2]
    have pe i (hi : i<N) : 0≤e i := by dsimp only [e]; linarith [(box i hi).2.2.1]
    have balance k : a k-a 0=(∑ i∈range k,d i)-(∑ i∈range k,e i) := by
      induction k with
      | zero => simp
      | succ k ih => rw [sum_range_succ,sum_range_succ]; dsimp only [d,e]; linarith only [ih]
    have mass : (∑ i∈range N,d i)=E s a := by
      have eq := balance N; rw [wrap] at eq; linarith only [eq]
    have bound i (hi : i<N) : 1-s i≤a 0+E s a := by
      have pref := balance i; have neg : 0≤∑ j∈range i,e j := sum_nonneg fun j hj => pe _ (by
        have b := mem_range.mp hj; omega)
      have tail := sum_le_sum_of_subset_of_nonneg (range_mono (show i+1≤N by omega))
        (fun j hj _ => pd j (mem_range.mp hj)); rw [mass,sum_range_succ] at tail
      have ident : 1-s i=a i+d i := by dsimp only [d]; ring
      linarith only [pref,neg,tail,ident]
    let b := max 0 (1-a 0-E s a)
    have sb i (hi : i<N) : b≤s i := max_le (box i hi).1 (by linarith only [bound i hi])
    have a0 : 0≤a 0 := by
      rw [←wrap]; have := (box (N-1) (by omega)).2.1
      simpa [Nat.sub_add_cancel N0] using this
    have a1 : a 0≤1 := by linarith [(box 0 N0).1,(box 0 N0).2.2.2]
    have b0 : 0≤b := le_max_left ..; have b1 : b≤1 := by linarith [sb 0 N0,(box 0 N0).2.2.2]
    have cost : L s a (a 0)+L s a (1-b)=(N:ℝ)*(1-a 0-b)+E s a := by
      dsimp only [L,E]; rw [←sum_add_distrib]
      have term i (hi : i∈range N) : (1-min (s i) (1-a 0)-min (a (i+1)) (a 0))+
          (1-min (s i) (1-(1-b))-min (a (i+1)) (1-b))=(1-a 0-b)+(1-s i-a (i+1)) := by
        have q := box i (mem_range.mp hi); have al := low (i+1) (mem_range.mp hi)
        rw [min_eq_left (by linarith only [q.2.2.1,al]),min_eq_right al,sub_sub_cancel,
          min_eq_right (sb i (mem_range.mp hi)),
          min_eq_left (by linarith [sb i (mem_range.mp hi),q.2.2.1])]; ring
      rw [sum_congr rfl term,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
    have rate : 1-a 0-b≤E s a := by have h := le_max_right 0 (1-a 0-E s a); dsimp only [b]; linarith
    have count : (N:ℝ)=2*(h:ℝ)+1 := by dsimp [N]; push_cast; ring
    have both := mul_le_mul_of_nonneg_left rate (Nat.cast_nonneg N (α:=ℝ)); rw [count] at cost both
    by_cases cheap : L s a (a 0)≤(h+1:ℝ)*E s a
    · exact ⟨a 0,⟨a0,a1⟩,cheap⟩
    · exact ⟨1-b,⟨by linarith,by linarith⟩,by linarith only [cost,both,lt_of_not_ge cheap]⟩
  · intro z box s a; have p := box.1; have u := box.2
    have part (f : ℕ → ℝ) (A B C : ℝ) (left : ∀ i<h,f i=A) (middle : f h=B)
        (right : ∀ i<h,f (h+1+i)=C) : (∑ i∈range N,f i)=(h:ℝ)*A+B+h*C := by
      rw [show N=h+1+h by dsimp [N]; omega,sum_range_add,sum_range_succ,middle]
      rw [sum_congr rfl (fun i hi => left i (mem_range.mp hi)),
        sum_congr rfl (fun i hi => right i (mem_range.mp hi))]; simp
    have groups (i : ℕ) (l : i<h) : s i=1-z ∧ a (i+1)=z ∧ s (h+1+i)=1 ∧ a (h+1+i+1)=0 := by
      simp [s,a,l.le,show i+1≤h by omega,show ¬h+1+i≤h by omega,show ¬h+1+i+1≤h by omega]
    have spot : s h=1-z ∧ a (h+1)=0 := by simp [s,a]
    refine ⟨⟨by simp [a,hn.not_ge],?_,?_⟩,?_,?_⟩
    · intro i _; simp only [a]; split_ifs <;> linarith
    · intro i hi; dsimp only [s,a]
      split_ifs <;> (try omega) <;> norm_num <;> (repeat' constructor) <;> linarith
    · dsimp only [E]; apply Eq.trans (part _ 0 z 0 ?_ ?_ ?_) (by ring)
      · intro i hi; rw [(groups i hi).1,(groups i hi).2.1]; ring
      · rw [spot.1,spot.2]; ring
      · intro i hi; rw [(groups i hi).2.2.1,(groups i hi).2.2.2]; ring
    · have val t (ht : t∈Icc (0:ℝ) 1) : L s a t=(h:ℝ)*|t-z|+max t z+h*t := by
        apply part _ _ _ _
        · intro i hi; rw [(groups i hi).1,(groups i hi).2.1]; rcases le_total t z with le|ge
          · rw [min_eq_left (by linarith),min_eq_right le,abs_of_nonpos (sub_nonpos.mpr le)]; ring
          · rw [min_eq_right (by linarith),min_eq_left ge,abs_of_nonneg (sub_nonneg.mpr ge)]; ring
        · rw [spot.1,spot.2,min_eq_left ht.1]; rcases le_total t z with le|ge
          · rw [min_eq_left (by linarith),max_eq_right le]; ring
          · rw [min_eq_right (by linarith),max_eq_left ge]; ring
        · intro i hi; rw [(groups i hi).2.2.1,(groups i hi).2.2.2,min_eq_left ht.1,
            min_eq_right (by linarith [ht.1])]; ring
      refine ⟨⟨0,⟨le_rfl,by norm_num⟩,?_⟩,?_⟩
      · rw [val 0 (by constructor <;> norm_num),zero_sub,abs_neg,abs_of_nonneg p,
          max_eq_right p]; ring
      · rintro y ⟨t,ht,rfl⟩; rw [val t ht]
        nlinarith only [mul_le_mul_of_nonneg_left (neg_le_abs (t-z)) (Nat.cast_nonneg h (α:=ℝ)),
          le_max_right t z]

end MathlibExt.Probability
