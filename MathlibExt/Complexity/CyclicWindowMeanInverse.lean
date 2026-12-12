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

/-- **Local signed mean displacements identify positive histograms on an odd cycle.**
On a cycle of at least three bins, condition on three consecutive bins. Report the
mean displacement from the central bin, using offsets $-1,0,1$. On an odd cycle
these readings determine every mass without reporting any window totals. On any cycle
one additional ratio of neighboring masses suffices. Without that ratio, even cycles
can have different positive laws with identical readings.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, uses a positive distribution on a finite
alphabet. The parity boundary for reconstructing a cyclic histogram from local mean
displacements is proved here. -/
theorem cyclic_window_mean_inverse (n : ℕ) (p q : ℕ → ℝ) (pp : ∀ i, 0 < p i) (pq : ∀ i, 0 < q i)
    (sp : ∑ i ∈ range n, p i = 1) (sq : ∑ i ∈ range n, q i = 1)
    (per : ∀ i, p (i + n) = p i ∧ q (i + n) = q i) :
    let m := fun (p : ℕ → ℝ) i => (p (i+2)-p i)/(p i+p (i+1)+p (i+2))
    (∀ i,m p i=m q i) → (Odd n ∨ p 0*q 1=q 0*p 1) → p=q := by
  intro m obs anchor
  let r := fun i => q i/p i; let D := fun i => r (i+1)-r i
  let L := fun i => (1+m p i)*p i; let R := fun i => (1-m p i)*p (i+2)
  have den (x : ℕ → ℝ) (px : ∀ i,0<x i) i : 0<x i+x (i+1)+x (i+2) :=
    add_pos (add_pos (px i) (px _)) (px _)
  have model (x : ℕ → ℝ) (px : ∀ i,0<x i) i : (1-m x i)*x (i+2)=(1+m x i)*x i+m x i*x (i+1) := by
    dsimp only [m]; field_simp [(den _ px _).ne']; ring
  have pos i : 0<L i ∧ 0<R i := by
    have h := den _ pp i; dsimp only [L,R,m]
    constructor
    · apply mul_pos _ (pp i)
      have v : -(1:ℝ)<(p (i+2)-p i)/(p i+p (i+1)+p (i+2)) := by
        apply (lt_div_iff₀ h).mpr; linarith only [pp (i+1),pp (i+2)]
      linarith only [v]
    · apply mul_pos _ (pp _); apply sub_pos.mpr; rw [div_lt_one h]; linarith only [pp i,pp (i+1)]
  have step i : R i*D (i+1)= -(L i)*D i := by
    have h := model p pp i; have g := model q pq i; rw [←obs i] at g
    have qr j : p j*r j=q j := by dsimp only [r]; field_simp [(pp j).ne']
    dsimp only [D,R,L]; rw [←qr i,←qr (i+1),←qr (i+2)] at g
    linear_combination g-r (i+1)*h
  let P := fun i => ∏ j∈range i,L j/R j
  have pP i : 0<P i := prod_pos (fun j _ => div_pos (pos j).1 (pos j).2)
  have form i : D i=(-1:ℝ)^i*P i*D 0 := by
    induction i with
    | zero => simp [P]
    | succ i ih =>
      have h := step i; rw [ih] at h
      dsimp only [P]; rw [prod_range_succ,pow_succ]; field_simp [(pos i).2.ne']
      linear_combination h
  have d0 : D 0=0 := by
    rcases anchor with odd|v
    · have w := form n; rw [odd.neg_one_pow] at w
      have qn : q n=q 0 := by simpa only [Nat.zero_add] using (per 0).2
      have pn : p n=p 0 := by simpa only [Nat.zero_add] using (per 0).1
      have same : D n=D 0 := by
        dsimp only [D,r]; rw [Nat.add_comm n 1,(per 1).1,(per 1).2,qn,pn]
      rw [same] at w; apply mul_left_cancel₀ (show 1+P n≠0 by linarith only [pP n])
      linear_combination w
    · dsimp only [D,r]; field_simp [(pp 0).ne',(pp 1).ne']; linear_combination v
  have flat i : r i=r 0 := by
    induction i with
    | zero => rfl
    | succ i ih => have z := form i; rw [d0,mul_zero] at z; exact (sub_eq_zero.mp z).trans ih
  have cell i : q i=r 0*p i := (eq_div_iff (pp i).ne').mp (flat i).symm |>.symm
  have h := sq; simp_rw [cell,←mul_sum,sp,mul_one] at h
  funext i; rw [cell,h,one_mul]

end MathlibExt.Probability
