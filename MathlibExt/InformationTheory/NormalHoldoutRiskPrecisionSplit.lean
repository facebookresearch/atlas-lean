/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace InformationTheory
open Set Finset

/-- **How to split a normal sample when holdout squared errors estimate noise variance.**
Fit a common mean on $n$ independent unit-variance Gaussian observations and average squared
residuals from $m$ independent holdouts. Divide by $1+1/n$ to remove the inflation from
estimating the mean. In units of twice the noise variance squared, the resulting variance
is $[x^2+m-1]/(mx^2)$, where $x=n+1$. The shared training mean makes distinct squared
residuals correlated. At fixed total $N=n+m>4$ the unique continuous optimum on $n,m\ge1$
satisfies $x^3-x=2m(m-1)$. The variance decreases strictly up to that split and increases
afterwards, so only adjacent integer splits around it can be best.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.3, p. 660, poses squared-loss estimation with Gaussian noise.
Proved here: the split for a mean-corrected holdout variance estimate using Gaussian moments.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem normal_holdout_risk_precision_split (N : ℝ) (hN : 4 < N) :
    let m := fun x : ℝ => N+1-x
    let V := fun x : ℝ => (x^2+m x-1)/(m x*x^2)
    let D := fun x : ℝ => x^3-x-2*m x*(m x-1)
    (∀ n : ℝ,0<n → ∀ j : ℕ,0<j → let u := 1+1/n
      let C := fun i k : Fin j => if i=k then 2*u^2 else 2/n^2
      (∑ i,∑ k,C i k)/(j^2*u^2)=2*((n+1)^2+j-1)/(j*(n+1)^2)) ∧
      ∃ q∈Ioo (2:ℝ) N,D q=0 ∧ (∀ x∈Icc (2:ℝ) N,D x=0 ↔ x=q) ∧
        StrictAntiOn V (Icc 2 q) ∧ StrictMonoOn V (Icc q N) ∧
        ∀ x∈Icc (2:ℝ) N,V q≤V x ∧ (V q=V x ↔ q=x) := by
  intro m V D
  have pos x (h : x∈Icc (2:ℝ) N) : 0<x ∧ 0<m x := by
    dsimp only [m]; constructor <;> linarith only [h.1,h.2]
  have inc : StrictMonoOn D (Icc 2 N) := by
    intro x hx y hy xy; have p := pos x hx; have pp := pos y hy
    have a : 0<y^2+x*y+x^2-1 := by
      nlinarith only [mul_pos p.1 pp.1,sq_nonneg y,hx.1,sq_nonneg (x-1)]
    have b : 0<m x+m y-1 := by dsimp only [m]; linarith only [hx.2,hy.2]
    have eq : m x-m y=y-x := by dsimp only [m]; ring
    dsimp only [D]
    nlinarith only [mul_pos (sub_pos.mpr xy) a,mul_pos (sub_pos.mpr xy) b,
      congrArg (fun z : ℝ => z*(m x+m y-1)) eq]
  have cont : Continuous D := by dsimp only [D,m]; fun_prop
  have lo : D 2<0 := by
    dsimp only [D,m]
    nlinarith only [hN,mul_pos (sub_pos.mpr hN) (show 0<N+1 by linarith only [hN])]
  have hi : 0<D N := by
    dsimp only [D,m]
    nlinarith only [hN,mul_pos (show 0<N by linarith only [hN])
      (show 0<N^2-1 by nlinarith only [hN,sq_nonneg (N-2)])]
  obtain ⟨q,qi,z⟩ := intermediate_value_Icc (by linarith only [hN] : (2:ℝ)≤N) cont.continuousOn
    ⟨lo.le,hi.le⟩
  have ui : q∈Ioo (2:ℝ) N := ⟨lt_of_le_of_ne qi.1 (fun e => lo.ne (e ▸ z)),
    lt_of_le_of_ne qi.2 (fun e => hi.ne' (e ▸ z))⟩
  have der x (hx : x∈Icc 2 N) : HasDerivAt V (D x/(x^3*(m x)^2)) x := by
    have xp := (pos _ hx).1; have mp := (pos _ hx).2
    have dm : HasDerivAt m (-1) x := (hasDerivAt_id x).const_sub (N+1)
    have u := (((hasDerivAt_id x).pow 2).add dm).sub_const 1
    convert (u.div (dm.mul ((hasDerivAt_id x).pow 2)) (mul_pos mp (sq_pos_of_pos xp)).ne')
      using 1 <;>
      first | rfl | (simp; dsimp only [D,m]; field_simp; ring)
  have dec : StrictAntiOn V (Icc 2 q) := strictAntiOn_of_deriv_neg (convex_Icc ..)
    (fun x hx => (der x ⟨hx.1,hx.2.trans qi.2⟩).continuousAt.continuousWithinAt) (by
      rw [interior_Icc]; intro x hx; have inI : x∈Icc (2:ℝ) N := ⟨hx.1.le,hx.2.le.trans qi.2⟩
      rw [(der x inI).deriv]
      exact div_neg_of_neg_of_pos (z ▸ inc inI qi hx.2)
        (mul_pos (pow_pos (pos _ inI).1 3) (sq_pos_of_pos (pos _ inI).2)))
  have rise : StrictMonoOn V (Icc q N) := strictMonoOn_of_deriv_pos (convex_Icc ..)
    (fun x hx => (der x ⟨qi.1.trans hx.1,hx.2⟩).continuousAt.continuousWithinAt) (by
      rw [interior_Icc]; intro x hx; have inI : x∈Icc (2:ℝ) N := ⟨qi.1.trans hx.1.le,hx.2.le⟩
      rw [(der x inI).deriv]
      exact div_pos (z ▸ inc qi inI hx.1)
        (mul_pos (pow_pos (pos _ inI).1 3) (sq_pos_of_pos (pos _ inI).2)))
  refine ⟨?_,q,ui,z,fun x hx => ⟨fun h => inc.injOn hx qi (h.trans z.symm),fun e => e ▸ z⟩,
    dec,rise,?_⟩
  · intro n np j jp u C; have jr : 0<(j:ℝ) := by exact_mod_cast jp
    have row i : (∑ k,C i k)=2*u^2+((j:ℝ)-1)*(2/n^2) := by
      rw [←add_sum_erase _ _ (mem_univ i)]; dsimp only [C]; simp only [ite_true]
      rw [sum_congr rfl (g:=fun _ => 2/n^2) (fun k hk => by simp [Ne.symm (ne_of_mem_erase hk)])]
      simp [Nat.cast_sub (show 1≤j by omega),nsmul_eq_mul]
    simp_rw [row,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    dsimp only [u]; field_simp; ring
  · intro x hx; rcases lt_trichotomy x q with h|e|h
    · have le := dec ⟨hx.1,h.le⟩ ⟨qi.1,le_rfl⟩ h; exact ⟨le.le,iff_of_false le.ne h.ne'⟩
    · subst x; simp
    · have le := rise ⟨le_rfl,qi.2⟩ ⟨h.le,hx.2⟩ h; exact ⟨le.le,iff_of_false le.ne h.ne⟩

end InformationTheory
