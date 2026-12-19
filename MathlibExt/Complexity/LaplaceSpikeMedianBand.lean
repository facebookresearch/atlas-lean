/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set Finset
open scoped BigOperators

/-- **The zero-median band under Laplace noise and a symmetric discrete slab.**
A prior puts mass $p>0$ at zero and equal positive masses $w_i$ at each pair $\pm a_i$,
where every $a_i>0$. Observe the latent location in unit-scale Laplace noise. For either
sign of the observation $y$, zero is a posterior median exactly when the imbalance
$B(|y|)=\sum_i w_i e^{-a_i}(e^{2\min(|y|,a_i)}-1)$ is at most $p$. If $p$ reaches
$B(\max a_i)$, zero remains a median regardless of the reading. Otherwise the readings
with zero as a median form one closed symmetric interval with a unique positive radius.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, fixes a positive finite reference law. The sharp
dead zone for a zero posterior median of a symmetric discrete prior under a Laplace likelihood
is proved here. -/
theorem laplace_spike_median_band {I : Type*} [Fintype I] (a w : I → ℝ) (j : I)
    (pa : ∀ i, 0 < a i) (pw : ∀ i, 0 < w i) (largest : ∀ i, a i ≤ a j) (p : ℝ) (pp : 0 < p) :
    let M := fun x y : ℝ => exp (-|y-x|)
    let U := fun y => ∑ i,w i*M (a i) y; let L := fun y => ∑ i,w i*M (-a i) y
    let Z := fun y => p*M 0 y; let med := fun y => U y≤L y+Z y ∧ L y≤U y+Z y
    let B := fun y => ∑ i,w i*exp (-a i)*(exp (2*min y (a i))-1)
    (∀ y,med y ↔ B |y|≤p) ∧ (B (a j)≤p ↔ ∀ y,med y) ∧
      (p<B (a j) → ∃! t,0<t ∧ t<a j ∧ B t=p ∧ ∀ y,med y ↔ |y|≤t) := by
  classical
  intro M U L Z med B
  have point y (hy : 0≤y) i : M (a i) y-M (-a i) y=
      exp (-y)*(exp (-a i)*(exp (2*min y (a i))-1)) := by
    dsimp only [M]; rw [sub_neg_eq_add,abs_of_nonneg (add_nonneg hy (pa i).le)];
    by_cases h : y≤a i
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h),neg_neg,mul_sub,mul_one,
        mul_sub,←exp_add,←exp_add,←exp_add]; congr 1 <;> ring_nf
    · rw [min_eq_right (le_of_not_ge h),abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h)),
        mul_sub,mul_one,mul_sub,←exp_add,←exp_add,←exp_add]; congr 1 <;> ring_nf
  have pos y (hy : 0≤y) : 0≤B y := sum_nonneg (fun i _ => mul_nonneg
    (mul_pos (pw i) (exp_pos _)).le (sub_nonneg.mpr (one_le_exp (mul_nonneg (by norm_num)
      (le_min hy (pa i).le)))))
  have reflect y : U (-y)=L y ∧ L (-y)=U y ∧ Z (-y)=Z y := by
    dsimp only [U,L,M,Z]; constructor
    · apply sum_congr rfl; intro i _; rw [show -y-a i= -(y- -a i) by ring,abs_neg]
    constructor
    · apply sum_congr rfl; intro i _; rw [show -y- -a i= -(y-a i) by ring,abs_neg]
    · simp
  have plus y (hy : 0≤y) : med y ↔ B y≤p := by
    have gap : U y-L y=exp (-y)*B y := by
      dsimp only [U,L,B]; rw [←sum_sub_distrib,mul_sum]; apply sum_congr rfl; intro i _
      rw [←mul_sub,point y hy i]; ring
    have zero : Z y=p*exp (-y) := by simp [Z,M,abs_of_nonneg hy]
    change U y≤L y+Z y ∧ L y≤U y+Z y ↔ _; rw [zero]; constructor
    · intro h; apply le_of_mul_le_mul_left _ (exp_pos (-y)); linarith only [gap,h.1]
    · intro h; have posB := mul_nonneg (exp_pos (-y)).le (pos y hy)
      constructor <;> linarith only [gap,posB,mul_le_mul_of_nonneg_left h (exp_pos (-y)).le,
        mul_pos pp (exp_pos (-y))]
  have all y : med y ↔ B |y|≤p := by
    rcases le_total 0 y with h|h
    · rw [abs_of_nonneg h]; exact plus y h
    · have e := plus (-y) (neg_nonneg.mpr h); dsimp only [med] at e ⊢
      rw [(reflect y).1,(reflect y).2.1,(reflect y).2.2,and_comm] at e; rwa [abs_of_nonpos h]
  have mono : Monotone B := by
    intro x y xy; apply sum_le_sum; intro i _
    apply mul_le_mul_of_nonneg_left _ (mul_pos (pw i) (exp_pos _)).le
    exact sub_le_sub_right (exp_le_exp.mpr (by linarith only [min_le_min_right (a i) xy])) _
  have strict : StrictMonoOn B (Icc 0 (a j)) := by
    intro x hx y hy xy
    have entry i : exp (2*min x (a i))≤exp (2*min y (a i)) :=
      exp_le_exp.mpr (by linarith only [min_le_min_right (a i) xy.le])
    apply sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (sub_le_sub_right (entry i) _)
      (mul_pos (pw i) (exp_pos _)).le)
    refine ⟨j,Finset.mem_univ _,?_⟩; rw [min_eq_left hx.2,min_eq_left hy.2]
    apply mul_lt_mul_of_pos_left _ (mul_pos (pw j) (exp_pos _))
    exact sub_lt_sub_right (exp_lt_exp.mpr (by linarith only [xy])) _
  have sat y (h : a j≤y) : B y=B (a j) := by
    dsimp only [B]; apply sum_congr rfl; intro i _
    rw [min_eq_right ((largest i).trans h),min_eq_right (largest i)]
  refine ⟨all,⟨fun le y => (all y).mpr ?_,fun h => by
    simpa [abs_of_pos (pa j)] using (all _).mp (h (a j))⟩,?_⟩
  · rcases le_total |y| (a j) with l|r; · exact (mono l).trans le
    rw [sat _ r]; exact le
  · intro h; have b0 : B 0=0 := by dsimp only [B]; simp [min_eq_left (pa _).le]
    obtain ⟨t,ht,eq⟩ := intermediate_value_Icc (pa j).le (f := B)
      (by dsimp only [B]; fun_prop) ⟨b0.trans_le pp.le,h.le⟩
    have lo := ht.1.lt_of_ne (by rintro rfl; linarith only [eq,b0,pp])
    have hi := ht.2.lt_of_ne (by rintro rfl; linarith only [eq,h])
    refine ⟨t,⟨lo,hi,eq,fun y => ?_⟩,fun b hb => strict.injOn ⟨hb.1.le,hb.2.1.le⟩ ht
      (hb.2.2.1.trans eq.symm)⟩
    rw [all,←eq]; constructor
    · intro z; by_contra! bad; by_cases above : |y|≤a j
      · exact (strict ht ⟨abs_nonneg _,above⟩ bad).not_ge z
      · rw [sat _ (le_of_not_ge above)] at z; linarith only [eq,h,z]
    · exact fun z => mono z

end MathlibExt.Probability
