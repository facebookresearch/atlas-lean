/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset
open scoped BigOperators

/-- **A mass imbalance characterizes exact absolute-loss decoding on a Walsh band.**
A finite Walsh band $B$ specifies the possible nonzero coefficients; the observed real table
may be changed arbitrarily on a known set $A$ of cube sites. For any real table $h$, the least
value of the increase in total absolute loss $\sum_x|h(x)-e(x)|-\sum_x|e(x)|$ over errors $e$
supported in $A$ is the absolute mass of $h$ off $A$ minus its absolute mass on $A$. Unique
decoding for every corruption holds exactly when that gap is positive for every nonzero band
increment $h$. The numerical condition $2|A||B|<2^n$ suffices for band $B$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 5.15(a), p. 135, asks about the normalized point kernel of a
Walsh band. The sharp absolute-loss change under arbitrary corruption on prescribed sites, the
necessary and sufficient condition for unique recovery, and a band-size certificate for that
condition are proved here. -/
theorem walsh_band_absolute_decoding {n : ℕ} (A : Finset (BoolCube n))
    (B : Finset (Finset (Fin n))) :
    let band := fun (h : BoolCube n → ℝ) => ∀ S,S∉B → boolFourierCoeff n h S=0
    let bad := fun (e : BoolCube n → ℝ) => ∀ x,x∉A → e x=0
    let loss := fun (h e : BoolCube n → ℝ) => ∑ x,|h x-e x|
    let gap := fun h : BoolCube n → ℝ => (∑ x,|h x|)-2*∑ x∈A,|h x|
    let dec := ∀ h,band h → h≠0 → ∀ e,bad e → loss 0 e<loss h e
    (∀ h,IsLeast {d : ℝ | ∃ e,bad e ∧ loss h e-loss 0 e=d} (gap h)) ∧
      (dec ↔ ∀ h,band h → h≠0 → 0<gap h) ∧
      (2*A.card*B.card<2^n → dec) := by
  classical
  intro band bad loss gap dec
  have least h : IsLeast {d : ℝ | ∃ e,bad e ∧ loss h e-loss 0 e=d} (gap h) := by
    let e := fun x => if x∈A then h x else 0
    have expand (v : BoolCube n → ℝ) : loss h v-loss 0 v=∑ x,(|h x-v x|-|v x|) := by
      simp [loss,sum_sub_distrib]
    have cap : gap h=∑ x, (|h x|-(if x∈A then 2*|h x| else 0)) := by
      simp [gap,sum_sub_distrib,mul_sum]
    rw [cap]; constructor
    · refine ⟨e,fun x no => ite_eq_right no,?_⟩; rw [expand]; apply sum_congr rfl; intro x _
      by_cases mem : x∈A <;> simp [e,mem]; ring
    · rintro _ ⟨v,hv,rfl⟩; rw [expand]; apply sum_le_sum; intro x _
      by_cases mem : x∈A
      · rw [ite_eq_left mem]; have tri := abs_sub_le (v x) (h x) 0
        rw [abs_sub_comm (v x) (h x)] at tri; simp only [sub_zero] at tri
        linarith only [tri]
      · simp [mem,hv x mem]
  have iffGap : dec ↔ ∀ h,band h → h≠0 → 0<gap h := by
    constructor
    · intro d h b nz; obtain ⟨e,be,eq⟩ := (least h).1; rw [←eq]; exact sub_pos.mpr (d h b nz e be)
    · intro d h b nz e be; exact sub_pos.mp ((d h b nz).trans_le ((least h).2 ⟨e,be,rfl⟩))
  refine ⟨least,iffGap,?_⟩; intro small; apply iffGap.mpr; intro h hb nz
  let M := ∑ x,|h x|
  have positive : 0<M := by
    by_contra! z; have eq := le_antisymm z (sum_nonneg fun _ _ => abs_nonneg _)
    have all := (sum_eq_zero_iff_of_nonneg (fun x _ => abs_nonneg (h x))).mp eq
    exact nz (funext fun x => abs_eq_zero.mp (all x (mem_univ _)))
  have unit S (x : BoolCube n) : |cubeChi n S x|=1 := by
    have e := cubeChi_mul_self n S x; rw [←sq,←sq_abs] at e
    nlinarith only [e,abs_nonneg (cubeChi n S x)]
  have cf S : |boolFourierCoeff n h S|≤M/(2:ℝ)^n := by
    rw [boolFourierCoeff_eq_sum_div_two_pow,abs_div,abs_of_pos (by positivity : 0<(2:ℝ)^n)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (abs_sum_le_sum_abs ..).trans_eq (sum_congr rfl (fun x _ => by rw [abs_mul,unit,mul_one]))
  have point x : |h x|≤B.card*(M/(2:ℝ)^n) := by
    have rep : h x=∑ S∈B,boolFourierCoeff n h S*cubeChi n S x := by
      rw [←sum_boolFourierCoeff_mul_cubeChi h x]; symm; apply sum_subset (subset_univ _)
      intro S _ notin; rw [hb S notin,zero_mul]
    rw [rep]; apply (abs_sum_le_sum_abs ..).trans
    calc _ ≤ ∑ _S∈B,M/(2:ℝ)^n := sum_le_sum (fun S _ => by rw [abs_mul,unit,mul_one]; exact cf S)
         _ = _ := by simp
  have le := sum_le_sum (s := A) (fun x _ => point x); rw [sum_const,nsmul_eq_mul] at le
  have cut : (2:ℝ)*A.card*B.card<(2:ℝ)^n := by exact_mod_cast small
  have bd : 2*(A.card*(B.card*(M/(2:ℝ)^n)))<M := by
    field_simp; exact cut
  dsimp only [gap]; change 0<M-_; linarith only [le,bd]

end BooleanCube
