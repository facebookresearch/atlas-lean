/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

namespace InformationTheory
open Finset Real

/-- **Block averages retain the sign of a geometric autocorrelation.**
A stationary signal has covariance $v r^{|k|}$ at lag $k$, with $0<|r|<1$ and $v>0$.
Average disjoint blocks of $M$ observations and add independent noise of variance $e$ per
block. The covariance of adjacent blocks has the sign of $r$, even when $M$ is even. The
variance and the first two positive-lag covariances recover $r,v,e$. A closed form is
provided for every positive block lag.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, p. 233 (stationary processes described by an autocovariance function).
Proved here: the rectangular-block covariances and three-reading inverse.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem block_average_covariance_inversion (n : ℕ) (r v e : ℝ) (vr : 0 < v)
    (nz : r ≠ 0) (stable : |r| < 1) :
    let M := n+1
    let G := ∑ i ∈ range M,r^i
    let C := fun h : ℕ => v/(M:ℝ)^2 *
      (∑ i ∈ range M,∑ j ∈ range M,r^((h+1)*M+j-i))
    let H := ∑ i ∈ range M,∑ j ∈ range M,r^(i-j+(j-i))
    let V := v/(M:ℝ)^2*H+e
    let mag := |C 1/C 0|^((1:ℝ)/M)
    let phi := if 0<C 0 then mag else -mag
    let var := C 0*(M:ℝ)^2/(phi*(∑ i ∈ range M,phi^i)^2)
    (∀ h,C h=v/(M:ℝ)^2*r*G^2*(r^M)^h) ∧ C 0≠0 ∧ phi=r ∧ var=v ∧
      V-var/(M:ℝ)^2*(∑ i ∈ range M,∑ j ∈ range M,phi^(i-j+(j-i)))=e := by
  intro M G C H V mag phi var
  have mp : 0<(M:ℝ) := by dsimp [M]; positivity
  have gp : 0<G := by
    have gm := geom_sum_mul r M
    change G*(r-1)=r^M-1 at gm
    have less : r^M<1 := lt_of_le_of_lt (le_abs_self _) (by
      rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) stable (Nat.succ_ne_zero _))
    have neg : r-1<0 := sub_neg.mpr ((le_abs_self _).trans_lt stable)
    by_contra! bad; nlinarith only [gm,less,mul_nonneg_of_nonpos_of_nonpos bad neg.le]
  have formula h : C h=v/(M:ℝ)^2*r*G^2*(r^M)^h := by
    have inner i (hi : i∈range M) : (∑ j ∈ range M,r^((h+1)*M+j-i))=
        r^(n-i)*(r*(r^M)^h*G) := by
      have eq j : (h+1)*M+j-i=(n-i)+(1+M*h)+j := by
        rw [Nat.add_mul,Nat.mul_comm M h]; dsimp only [M] at hi ⊢
        simp only [mem_range] at hi; omega
      simp_rw [eq,pow_add,pow_mul,pow_one,←mul_sum]; dsimp only [G]; ring
    dsimp only [C]; rw [sum_congr rfl inner,←sum_mul]; change _ *((∑ i ∈ range (n+1),r^(n-i))*_)=_
    rw [sum_flip (fun i => r^i)]; dsimp only [G,M]; ring
  have c0 : C 0=v/(M:ℝ)^2*r*G^2 := by rw [formula]; simp
  have non : C 0≠0 := by rw [c0]; positivity
  have ratio : C 1/C 0=r^M := by rw [formula 1,pow_one,←c0]; field_simp [non]
  have recover : mag=|r| := by
    dsimp only [mag]; rw [ratio,abs_pow,←Real.rpow_natCast,←Real.rpow_mul (abs_nonneg _)]
    field_simp [mp.ne']; rw [Real.rpow_one]
  have sign : 0<C 0 ↔ 0<r := by
    rw [c0,mul_pos_iff_of_pos_right (sq_pos_of_pos gp),
      mul_pos_iff_of_pos_left (div_pos vr (sq_pos_of_pos mp))]
  have exactPhi : phi=r := by
    dsimp only [phi]; by_cases h : 0<C 0
    · rw [ite_eq_left h,recover,abs_of_pos (sign.mp h)]
    · rw [ite_eq_right h,recover,abs_of_nonpos (le_of_not_gt (fun yes => h (sign.mpr yes))),neg_neg]
  have exactV : var=v := by
    dsimp only [var]; rw [exactPhi,c0]; change _/(r*G^2)=_
    field_simp [mp.ne',nz,gp.ne']
  refine ⟨formula,non,exactPhi,exactV,?_⟩; rw [exactPhi,exactV]; dsimp only [V,H]; ring

end InformationTheory
