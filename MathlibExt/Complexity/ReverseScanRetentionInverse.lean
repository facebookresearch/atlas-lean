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
open Finset Set
open scoped BigOperators

/-- **One reverse-direction reading calibrates a truncated first-success histogram.**
Inspect $n+2$ independent bits with interior biases in a fixed order; discard runs with
no success. Suppose the conditional first-success frequencies $a_i$ are positive and
sum to one, with $a_0<1$. The forward histogram alone allows *every* retention chance
$t\in(0,1)$, and at that chance fixes bias $i$ to $ta_i/(1-t\sum_{j<i}a_j)$.
If the same experiment is scanned in reverse order, let $b$ be the conditional chance
of reporting the original first label. Such a reading fits precisely for $0<b<a_0$.
Then the unique retention is $(a_0-b)/(a_0(1-b))$, and all inspected biases are fixed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, introduces independent bits of differing biases.
The forward-only identification set and its collapse after one reverse-scan reading are proved
here. -/
theorem reverse_scan_retention_inverse (n : ℕ) (a : ℕ → ℝ) (pos : ∀ i < n + 2, 0 < a i)
    (unit : (∑ i ∈ range (n + 2), a i) = 1) (small : a 0 < 1) (b : ℝ) :
    let N := n+2
    let A := fun k => ∑ i∈range k,a i
    let D := fun (p : ℕ → ℝ) k => ∏ i∈range k,(1-p i)
    let R := fun p => 1-D p N
    let P := fun t i => t*a i/(1-t*A i)
    let fit := fun p => (∀ i<N,p i∈Ioo (0:ℝ) 1) ∧ ∀ i<N,D p i*p i/R p=a i
    let read := fun p => p 0*(∏ j∈range (n+1),(1-p (j+1)))/R p
    let z := (a 0-b)/(a 0*(1-b))
    (∀ t∈Ioo (0:ℝ) 1,fit (P t) ∧ R (P t)=t) ∧
      ((∃ p,fit p ∧ read p=b) ↔ 0<b ∧ b<a 0) ∧
      ∀ p,fit p → read p=b → R p=z ∧ ∀ i<N,p i=P z i := by
  intro N A D R P fit read z
  have h0 : 0<N := by dsimp only [N]; omega
  have p0 := pos 0 h0
  have an k : A (k+1)=A k+a k := sum_range_succ ..
  have az : A 0=0 := sum_empty
  have dn p k : D p (k+1)=D p k*(1-p k) := prod_range_succ ..
  have pre k (hk : k≤N) : A k≤1 := by
    rw [←unit]; exact sum_le_sum_of_subset_of_nonneg (range_mono hk)
      (fun i hi _ => (pos i (mem_range.mp hi)).le)
  have construct t (ht : t∈Ioo (0:ℝ) 1) : fit (P t) ∧ R (P t)=t := by
    have rem k (hk : k≤N) : 0<1-t*A k := by
      have l := mul_le_mul_of_nonneg_left (pre k hk) ht.1.le; linarith only [l,ht.2]
    have den k (hk : k≤N) : D (P t) k=1-t*A k := by
      induction k with
      | zero => simp [D,az]
      | succ k ih =>
        rw [dn,ih (by omega),an]; dsimp only [P]; field_simp [(rem k (by omega)).ne']; ring
    have ret : R (P t)=t := by change 1-D (P t) N=t; rw [den _ le_rfl,show A N=1 from unit]; ring
    refine ⟨⟨?_,?_⟩,ret⟩
    · intro i hi
      refine ⟨div_pos (mul_pos ht.1 (pos _ hi)) (rem _ hi.le),(div_lt_one (rem _ hi.le)).mpr ?_⟩
      have v := rem (i+1) hi; rw [an] at v; linarith only [v]
    · intro i hi; rw [den _ hi.le,ret]; dsimp only [P]; field_simp [(rem _ hi.le).ne',ht.1.ne']
  have info p (ok : fit p) : R p∈Ioo (0:ℝ) 1 ∧ (∀ i<N,p i=P (R p) i) ∧
      read p*(1-R p*a 0)=a 0*(1-R p) := by
    have survival k (hk : k≤N) : 0<D p k := prod_pos (fun i hi => sub_pos.mpr
      (ok.1 _ ((mem_range.mp hi).trans_le hk)).2)
    have allLt : D p N<1 := by
      have h := prod_lt_prod₀ (s := range N) (fun i hi => sub_pos.mpr (ok.1 _ (mem_range.mp hi)).2)
        (g := fun _ => (1:ℝ)) (fun i hi => by linarith only [(ok.1 _ (mem_range.mp hi)).1])
        ⟨0,mem_range.mpr h0,by linarith only [(ok.1 _ h0).1]⟩
      simpa using h
    have hr : R p∈Ioo (0:ℝ) 1 :=
      ⟨sub_pos.mpr allLt,by dsimp only [R]; linarith only [survival N le_rfl]⟩
    have first i (hi : i<N) := (div_eq_iff hr.1.ne').mp (ok.2 i hi)
    have den k (hk : k≤N) : D p k=1-R p*A k := by
      induction k with
      | zero => simp [D,az]
      | succ k ih =>
        rw [dn,an]; have e := first k hk; linarith only [e,ih (by omega)]
    have known i (hi : i<N) : p i=P (R p) i := by
      dsimp only [P]; rw [←den _ hi.le]; apply (eq_div_iff (survival i hi.le).ne').mpr
      linarith only [first i hi]
    have f0 : p 0=R p*a 0 := by rw [known _ h0]; simp [P,az]
    have tail : (∏ j∈range (n+1),(1-p (j+1)))*(1-p 0)=D p N :=
      (prod_range_succ' (fun i => 1-p i) (n+1)).symm
    refine ⟨hr,known,?_⟩; dsimp only [read]; rw [←f0]; apply (div_mul_eq_mul_div ..).trans
    apply (div_eq_iff hr.1.ne').mpr; rw [mul_assoc,tail]; rw [f0]; dsimp only [R]; ring
  have solve p (ok : fit p) (rev : read p=b) : (0<b ∧ b<a 0) ∧ R p=z := by
    obtain ⟨hr,_,eq⟩ := info p ok; rw [rev] at eq
    have den : 0<1-R p*a 0 := by nlinarith only [mul_lt_mul_of_pos_left small hr.1,hr.2]
    have form : b=a 0*(1-R p)/(1-R p*a 0) := (eq_div_iff den.ne').mpr eq
    have bb : b<a 0 := by
      rw [form]; apply (div_lt_iff₀ den).mpr
      nlinarith only [mul_pos (mul_pos p0 hr.1) (sub_pos.mpr small)]
    refine ⟨⟨form ▸ div_pos (mul_pos p0 (sub_pos.mpr hr.2)) den,bb⟩,?_⟩
    apply (eq_div_iff (mul_pos p0 (sub_pos.mpr (bb.trans small))).ne').mpr; linarith only [eq]
  refine ⟨construct,⟨fun ⟨p,ok,rev⟩ => (solve p ok rev).1,?_⟩,fun p ok rev => ?_⟩
  · rintro ⟨pb,bb⟩; have den := mul_pos p0 (sub_pos.mpr (bb.trans small))
    have hz : z∈Ioo (0:ℝ) 1 := ⟨div_pos (sub_pos.mpr bb) den,(div_lt_one den).mpr
      (by nlinarith only [mul_pos pb (sub_pos.mpr small)])⟩
    obtain ⟨ok,ret⟩ := construct z hz; refine ⟨P z,ok,?_⟩
    have e := (info _ ok).2.2; rw [ret] at e
    have cross := div_mul_cancel₀ (a 0-b) den.ne'; change z*(a 0*(1-b))=a 0-b at cross
    have denom : 0<1-z*a 0 := by nlinarith only [mul_lt_mul_of_pos_left small hz.1,hz.2]
    apply mul_right_cancel₀ denom.ne'
    linarith only [e,cross]
  · have ret := (solve p ok rev).2; exact ⟨ret,fun i hi => ret ▸ (info _ ok).2.1 i hi⟩

end MathlibExt.Probability
