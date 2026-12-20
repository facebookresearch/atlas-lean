/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeSpectral
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **A monotone table's singleton domination gap counts its minority weighted pivotal signs.**
For $i\in S$, split the nonnegative coordinate derivative according to the two signs of
$\chi_{S\setminus\{i\}}$. Its two masses have sum $\widehat f(\{i\})$ and difference
$\widehat f(S)$. Twice the smaller mass is the gap to $|\widehat f(S)|$, which vanishes
exactly when one mass is zero. A maximum absolute coefficient has degree at most one. For
every monotone real-valued $f$ and coordinate $i$, put $a=\widehat f(\{i\})$ and let $N_i$
count the sets $S$ containing $i$ with $|\widehat f(S)|=a$; then $N_i a^2\le\mathrm{Inf}_i(f)$.
If moreover $f$ takes only the values $\pm1$ and $a>0$, then $N_i\le 1/a$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 3.10, p. 86, asks for singleton domination of nonconstant
coefficients of a monotone sign table and attainment of the spectral maximum on levels zero or
one. The exact gap as twice the minority parity mass on a pivotal fiber, its equality criterion
and the count bound for saturating labels, are proved here. -/
theorem monotone_walsh_pivotal_deficit {n : ℕ} (f : BoolCube n → ℝ) (mono : Monotone f) :
    let c := boolFourierCoeff n f
    let d := fun i x => cubeVal (x i)*((f x-f (flipCoord x i))/2)
    let m := fun i (S : Finset (Fin n)) (s : ℝ) =>
      𝔼 x,if cubeChi n (S.erase i) x=s then d i x else 0
    let sat := fun i => univ.filter (fun S : Finset (Fin n) => i∈S ∧ |c S|=c {i})
    (∀ S,∀ i∈S, c {i}=m i S 1+m i S (-1) ∧ c S=m i S 1-m i S (-1) ∧
      c {i}-|c S|=2*min (m i S 1) (m i S (-1)) ∧ |c S|≤c {i} ∧
      (|c S|=c {i} ↔ m i S 1=0 ∨ m i S (-1)=0)) ∧
      (∃ T : Finset (Fin n),T.card≤1 ∧ ∀ S,|c S|≤|c T|) ∧
      ∀ i,(sat i).card*c {i}^2 ≤ boolInfluence f i ∧
        ((∀ x,f x=1 ∨ f x= -1) → 0<c {i} → (sat i).card ≤ 1/c {i}) := by
  classical
  intro c d m sat
  have pos i x : 0≤d i x := by
    have le (y : BoolCube n) (hy : y i=false) : f y≤f (flipCoord y i) := by
      apply mono; intro j; by_cases eq : j=i
      · subst j; simp [hy]
      · simp [flipCoord_apply_of_ne _ eq]
    cases eq : x i
    · have e := le x eq; dsimp only [d]; rw [eq]; simp; linarith
    · have e := le (flipCoord x i) (by simp [eq]); simp only [flipCoord_flipCoord] at e
      dsimp only [d]; rw [eq]; simp; linarith
  have split S i (hi : i∈S) : c {i}=m i S 1+m i S (-1) ∧ c S=m i S 1-m i S (-1) := by
    have cf T (ht : i∈T) : c T=𝔼 x,((f x-f (flipCoord x i))/2)*cubeChi n T x := by
      have e := boolFourierCoeff_comp_flipCoord f i T; rw [ite_eq_left ht] at e
      change boolFourierCoeff n f T=_; simp only [boolFourierCoeff_eq_expect] at e ⊢
      have dist x : (f x-f (flipCoord x i))/2*cubeChi n T x=
          (f x*cubeChi n T x-f (flipCoord x i)*cubeChi n T x)/2 := by ring
      simp_rw [dist,←expect_div,expect_sub_distrib]; linarith only [e]
    have both x : (if cubeChi n (S.erase i) x=1 then d i x else 0)+
        (if cubeChi n (S.erase i) x= -1 then d i x else 0)=d i x := by
      rcases cubeChi_eq_one_or_neg_one (S.erase i) x with h|h <;> norm_num [h]
    have diff x : (if cubeChi n (S.erase i) x=1 then d i x else 0)-
        (if cubeChi n (S.erase i) x= -1 then d i x else 0)=d i x*cubeChi n (S.erase i) x := by
      rcases cubeChi_eq_one_or_neg_one (S.erase i) x with h|h <;> norm_num [h]
    constructor
    · rw [cf _ (mem_singleton_self _ )]
      dsimp only [m]; rw [←expect_add_distrib]; simp_rw [both,cubeChi_singleton]
      exact expect_congr rfl fun x _ => mul_comm ..
    · rw [cf _ hi]; dsimp only [m]; rw [←expect_sub_distrib]; simp_rw [diff]
      apply expect_congr rfl; intro x _
      dsimp only [d,cubeChi]; rw [←mul_prod_erase S (fun j => cubeVal (x j)) hi]; ring
  have bound S i (hi : i∈S) := split S i hi
  have nonneg i S s : 0≤m i S s := expect_nonneg fun x _ => by split_ifs <;> simp [pos]
  have dom S i (hi : i∈S) : |c S|≤c {i} := by
    rw [(bound S i hi).1,(bound S i hi).2,abs_le]
    constructor <;> linarith only [nonneg i S 1,nonneg i S (-1)]
  refine ⟨?_,?_,?_⟩
  · intro S i hi; obtain ⟨plus,minus⟩ := split S i hi
    refine ⟨plus,minus,?_,dom S i hi,?_⟩ <;> rw [plus,minus] <;>
      rcases le_total (m i S 1) (m i S (-1)) with h|h <;>
      simp [abs_of_nonneg,abs_of_nonpos,sub_nonneg,h] <;> grind
  · obtain ⟨S,_,maximal⟩ := exists_max_image univ (fun S => |c S|) univ_nonempty
    rcases S.eq_empty_or_nonempty with e|⟨i,hi⟩
    · exact ⟨∅,by simp,fun T => e ▸ maximal T (mem_univ _)⟩
    · exact ⟨{i},by simp,fun T =>
        (maximal T (mem_univ _)).trans ((dom S i hi).trans (le_abs_self _))⟩
  · intro i
    have en : (sat i).card*c {i}^2=∑ S∈sat i,c S^2 := by
      rw [←nsmul_eq_mul,←sum_const]; apply sum_congr rfl; intro S hS
      have eq := (mem_filter.mp hS).2.2; rw [←eq,sq_abs]
    have bound : (sat i).card*c {i}^2≤boolInfluence f i := by
      rw [en,boolInfluence_eq_sum_sq]; apply sum_le_sum_of_subset_of_nonneg
      · intro S hS; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hS).2.1⟩
      · exact fun _ _ _ => sq_nonneg _
    refine ⟨bound,?_⟩; intro sign positive
    rw [boolInfluence_eq_boolFourierCoeff_of_monotone sign mono] at bound
    change (sat i).card*c {i}^2≤c {i} at bound
    apply (le_div_iff₀ positive).mpr
    apply (le_of_mul_le_mul_right (a := c {i}) _ positive)
    simpa only [sq,mul_assoc,one_mul] using bound

end BooleanCube
