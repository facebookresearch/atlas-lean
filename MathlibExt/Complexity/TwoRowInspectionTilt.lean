/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Real
open scoped BigOperators

/-- **An external mean fixes the tilt left by two selectively recorded inspection rows.**
Use length indices $0,\ldots,n+1$ and residual columns $0,\ldots,n$. At adjacent
inspection ages the two unnormalized rows are $e_j p_j$ and $e_j p_{j+1}$, where the
positive recording efficiencies $e_j$ are not known. Only separately normalized rows
are supplied. Two positive candidate laws agree on both rows precisely up to the
geometric tilt and reciprocal efficiency change stated below. One external mean then
identifies all length masses and the efficiency ratios, but not absolute efficiency.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, fixes a positive reference law on a finite
alphabet. Identification of a finite length profile from an external mean and two separately
normalized biased inspection rows is proved here. -/
theorem two_row_inspection_tilt (n : ℕ) (p q e f : ℕ → ℝ)
    (pp : ∀ i < n + 2, 0 < p i) (pq : ∀ i < n + 2, 0 < q i)
    (pe : ∀ i ≤ n, 0 < e i) (pf : ∀ i ≤ n, 0 < f i)
    (sp : ∑ i ∈ range (n + 2), p i = 1) (sq : ∑ i ∈ range (n + 2), q i = 1) :
    let Z := fun (r d : ℕ → ℝ) k => ∑ i∈range (n+1),d i*r (i+k)
    let T := fun r d k i => d i*r (i+k)/Z r d k
    let same := ∀ k≤1,∀ i≤n,T p e k i=T q f k i
    let mean := fun (r : ℕ → ℝ) => ∑ i∈range (n+2),(i:ℝ)*r i
    (same ↔ ∃ c>0,∃ t>0,∃ h>0,(∀ i<n+2,q i=c*t^i*p i) ∧ ∀ i≤n,f i=h*e i/t^i) ∧
      (same ∧ mean p=mean q ↔ (∀ i<n+2,q i=p i) ∧ ∃ h>0,∀ i≤n,f i=h*e i) := by
  intro Z T same mean
  have pos r d (rpos : ∀ i<n+2,0<r i) (dpos : ∀ i≤n,0<d i) k (hk : k≤1) : 0<Z r d k := by
    apply sum_pos _ ⟨0,mem_range.mpr (by omega)⟩
    intro i hi; have v := mem_range.mp hi; exact mul_pos (dpos i (by omega)) (rpos _ (by omega))
  have one : same ↔ ∃ c>0,∃ t>0,∃ h>0,(∀ i<n+2,q i=c*t^i*p i) ∧ ∀ i≤n,f i=h*e i/t^i := by
    constructor
    · intro obs; let k := fun j => Z q f j/Z p e j
      have pk j (hj : j≤1) : 0<k j := div_pos (pos _ _ pq pf j hj) (pos _ _ pp pe j hj)
      have cell j (hj : j≤1) i (hi : i≤n) : f i*q (i+j)=k j*(e i*p (i+j)) := by
        have v := (div_eq_div_iff (pos _ _ pp pe j hj).ne'
          (pos _ _ pq pf j hj).ne').mp (obs j hj i hi)
        dsimp only [k]; field_simp [(pos _ _ pp pe j hj).ne']; linarith only [v]
      let c := q 0/p 0; let t := k 1/k 0
      have pc : 0<c := div_pos (pq 0 (by omega)) (pp 0 (by omega))
      have pt : 0<t := div_pos (pk 1 le_rfl) (pk 0 (by decide))
      have tk : t*k 0=k 1 := div_mul_cancel₀ _ (pk 0 (by decide)).ne'
      have tilt i (hi : i<n+2) : q i=c*t^i*p i := by
        induction i with
        | zero => simp [c,(pp 0 (by omega)).ne']
        | succ i ih =>
          have u : i≤n := by omega
          have z := cell 0 (by decide) i u; rw [Nat.add_zero,ih (by omega)] at z
          have mul : f i*(c*t^i)=k 0*e i := by
            apply mul_right_cancel₀ (pp i (by omega)).ne'; linear_combination z
          apply mul_left_cancel₀ (pf i u).ne'; rw [pow_succ]
          linear_combination cell 1 le_rfl i u-t*p (i+1)*mul-e i*p (i+1)*tk
      refine ⟨c,pc,t,pt,k 0/c,div_pos (pk 0 (by decide)) pc,tilt,fun i hi => ?_⟩
      have v := cell 0 (by decide) i hi; rw [Nat.add_zero,tilt i (by omega)] at v
      apply (eq_div_iff (pow_pos pt _).ne').mpr; field_simp [pc.ne']
      apply mul_right_cancel₀ (pp i (by omega)).ne'
      linear_combination v
    · rintro ⟨c,pc,t,pt,h,ph,tilt,eff⟩ j hj i hi
      have eq l (hl : l≤n) : f l*q (l+j)=(h*c*t^j)*(e l*p (l+j)) := by
        rw [eff l hl,tilt _ (by omega),pow_add]; field_simp [(pow_pos pt l).ne']
      have norm : Z q f j=(h*c*t^j)*Z p e j := by
        dsimp only [Z]; rw [mul_sum]
        exact sum_congr rfl (fun l hl => eq l (by have := mem_range.mp hl; omega))
      dsimp only [T]; rw [eq i hi,norm]; field_simp [(pos _ _ pp pe j hj).ne',pc.ne',pt.ne',ph.ne']
  have apart (a b : ℕ → ℝ) (pa : ∀ i<n+2,0<a i) (sa : (∑ i∈range (n+2),a i)=1)
      (sb : (∑ i∈range (n+2),b i)=1) c t (pc : 0<c) (gt : 1<t)
      (fit : ∀ i<n+2,b i=c*t^i*a i) : mean a<mean b := by
    let m := mean a; let C := c*t^m
    have pm : 0<m := sum_pos'
      (fun i hi => mul_nonneg (Nat.cast_nonneg _) (pa _ (mem_range.mp hi)).le)
      ⟨1,mem_range.mpr (by omega),mul_pos (by norm_num) (pa _ (by omega))⟩
    have delta i (hi : i<n+2) : (i-m)*(b i-C*a i)=c*a i*((i:ℝ)-m)*(t^(i:ℝ)-t^m) := by
      rw [fit i hi,rpow_natCast]; dsimp only [C]; ring
    have nn i (hi : i<n+2) : 0≤((i:ℝ)-m)*(b i-C*a i) := by
      rw [delta i hi,mul_assoc]; apply mul_nonneg (mul_pos pc (pa i hi)).le
      rcases le_total (i:ℝ) m with l|r
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr l)
          (sub_nonpos.mpr (rpow_le_rpow_of_exponent_le gt.le l))
      · exact mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr (rpow_le_rpow_of_exponent_le gt.le r))
    have strict : 0<((0:ℕ)-m)*(b 0-C*a 0) := by
      rw [delta 0 (by omega),mul_assoc]; apply mul_pos (mul_pos pc (pa 0 (by omega)))
      have v : (0:ℝ)<m := pm; exact mul_pos_of_neg_of_neg (by simpa using neg_neg_of_pos pm)
        (sub_neg.mpr (rpow_lt_rpow_of_exponent_lt gt (by simpa using v)))
    have z := sum_pos' (s := range (n+2)) (fun i hi => nn i (mem_range.mp hi))
      ⟨0,mem_range.mpr (by omega),strict⟩
    have expand (i : ℕ) : ((i:ℝ)-m)*(b i-C*a i)=(i:ℝ)*b i-C*((i:ℝ)*a i)-m*b i+(m*C)*a i := by ring
    simp only [expand,sum_add_distrib,sum_sub_distrib,←mul_sum,sa,sb,mul_one] at z
    change 0<mean b-C*m-m+m*C at z; linarith only [z]
  refine ⟨one,⟨?_,?_⟩⟩
  · rintro ⟨obs,m⟩; obtain ⟨c,pc,t,pt,h,ph,tilt,eff⟩ := one.mp obs
    have t1 : t=1 := by
      rcases lt_trichotomy 1 t with gt|eq|lt
      · exact False.elim ((apart p q pp sp sq c t pc gt tilt).ne m)
      · exact eq.symm
      · have rev i (hi : i<n+2) : p i=c⁻¹*t⁻¹^i*q i := by rw [tilt i hi,inv_pow]; field_simp
        exact False.elim ((apart q p pq sq sp c⁻¹ t⁻¹ (inv_pos.mpr pc)
          ((one_lt_inv₀ pt).mpr lt) rev).ne m.symm)
    subst t; simp only [one_pow,mul_one,div_one] at tilt eff
    have v := sum_congr (s₁ := range (n+2)) rfl (fun i hi => tilt i (mem_range.mp hi))
    simp only [←mul_sum,sp,sq,mul_one] at v
    exact ⟨fun i hi => by rw [tilt i hi,←v,one_mul],h,ph,eff⟩
  · rintro ⟨eq,h,ph,eff⟩; refine ⟨one.mpr ⟨1,one_pos,1,one_pos,h,ph,?_,?_⟩,?_⟩
    · simpa only [one_pow,one_mul] using eq
    · simpa only [one_pow,div_one] using eff
    · exact sum_congr rfl (fun i hi => by rw [eq i (mem_range.mp hi)])

end MathlibExt.Probability
