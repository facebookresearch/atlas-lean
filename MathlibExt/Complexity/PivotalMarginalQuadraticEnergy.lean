/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeSpectral
public import MathlibExt.Probability.Hypercontractivity.LevelInequalities
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Real Finset
open scoped BigOperators

private lemma pivot {n : ℕ} (f : BoolCube n → ℝ) (sg : ∀ x, f x = 1 ∨ f x = -1)
    (inc : Monotone f) (i : Fin n) (x : BoolCube n) :
    let d := (f x-f (flipCoord x i))/2
    (d*cubeVal (x i)=0 ∨ d*cubeVal (x i)=1) ∧ d*cubeVal (x i)=d^2 := by
  intro d
  have ord (y : BoolCube n) (hy : y i=false) : f y≤f (flipCoord y i) := by
    apply inc; intro j; by_cases e : j=i
    · subst j; simp [hy]
    · simp [flipCoord_apply_of_ne _ e]
  rcases sg x with a|a <;> rcases sg (flipCoord x i) with b|b <;> cases h : x i
  all_goals norm_num [d,a,b,h]
  · have t := ord x h; linarith
  · have t := ord (flipCoord x i) (by simp [h]); rw [flipCoord_flipCoord] at t; linarith

/-- **The pivotal probabilities of a monotone sign rule bound its quadratic Fourier energy.**
Write $a_i$ for the probability that flipping bit $i$ changes the rule and set
$m_i=\min(a_i,1-a_i)$. For a universal $C$, twice the sum of squared degree-two Walsh
coefficients is at most $C\sum_i m_i^2\log(1/m_i)$, with zero terms at $m_i=0$.
In fact the coefficient at $\{i,j\}$ for distinct bits is the singleton coefficient at
$j$ of the indicator that $i$ is pivotal.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.57(d), p. 67, which asks for a second-level bound for
monotone sign functions with small maximum influence. The pivotal-indicator Fourier identity and
the logarithmic bound in terms of individual pivotal probabilities are proved here; no
asymptotic bound on maximum influence from part (e) is claimed. -/
theorem pivotal_marginal_quadratic_energy : ∃ C : ℝ, ∀ {n : ℕ} (f : BoolCube n → ℝ),
    (∀ x, f x = 1 ∨ f x = -1) → Monotone f →
    let a := boolInfluence f
    let m := fun i => min (a i) (1-a i)
    let g := fun i (x : BoolCube n) => (f x-f (flipCoord x i))/2*cubeVal (x i)
    (∀ i j, i ≠ j → boolFourierCoeff n (g i) {j}=boolFourierCoeff n f {i,j}) ∧
      2*(∑ S with S.card=2,(boolFourierCoeff n f S)^2) ≤ C*∑ i,(m i)^2*log (1/m i) := by
  classical
  obtain ⟨C,level⟩ := level_one_inequality
  refine ⟨C,?_⟩; intro n f sg inc a m g
  have bits i x := (pivot f sg inc i x).1
  have avg i : (𝔼 x,g i x)=a i := expect_congr rfl fun x _ => (pivot f sg inc i x).2
  have pair i j (ne : i≠j) : boolFourierCoeff n (g i) {j}=boolFourierCoeff n f {i,j} := by
    have e := boolFourierCoeff_derivative f i {i,j}; simp only [mem_insert_self,ite_true] at e
    rw [← e,boolFourierCoeff_eq_expect,boolFourierCoeff_eq_expect]
    apply expect_congr rfl; intro x _; dsimp only [g]; simp [cubeChi,ne,mul_assoc]
  refine ⟨pair,?_⟩
  have localB i : (∑ j ∈ univ.erase i,(boolFourierCoeff n f {i,j})^2) ≤
      C*((m i)^2*log (1/m i)) := by
    let h := if a i≤1/2 then g i else fun x => 1-g i x
    have values x : h x=0 ∨ h x=1 := by
      rcases bits i x with z|z <;> dsimp [h] <;> split_ifs <;> simp_all [g]
    have mean : (𝔼 x,h x)=m i := by
      dsimp only [h,m]; split_ifs with t
      · rw [avg,min_eq_left (by linarith)]
      · rw [expect_sub_distrib,Fintype.expect_const,avg,min_eq_right (by linarith)]
    have sm : m i≤1/2 := min_le_iff.mpr (by
      by_cases t : a i≤1/2 <;> first | exact Or.inl t | exact Or.inr (by linarith))
    have bound := level n h values (mean.trans_le sm)
    rw [mean] at bound
    have sh j (ne : i≠j) : (boolFourierCoeff n h {j})^2=(boolFourierCoeff n f {i,j})^2 := by
      dsimp only [h]; split_ifs
      · rw [pair i j ne]
      · rw [boolFourierCoeff_sub,boolFourierCoeff_const,pair i j ne]; simp
    have hp : (∑ j∈univ.erase i,(boolFourierCoeff n f {i,j})^2) =
        ∑ T∈(univ.erase i).image (fun j : Fin n => {j} : Fin n → Finset (Fin n)),
          (boolFourierCoeff n h T)^2 := by
      rw [sum_image (by intro x _ y _ e; simpa using e)]; apply sum_congr rfl; intro j hj
      exact (sh j (mem_erase.mp hj).1.symm).symm
    rw [hp]; apply (sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)).trans
      (bound.trans_eq (by ring)); intro T ht; obtain ⟨j,_,rfl⟩ := mem_image.mp ht; simp
  have rep i : (∑ j∈univ.erase i,(boolFourierCoeff n f {i,j})^2)=
      ∑ S∈univ.filter (fun S : Finset (Fin n) => S.card=2),
        if i∈S then (boolFourierCoeff n f S)^2 else 0 := by
    rw [← sum_filter]; apply sum_bij (fun j _ => {i,j})
    · intro j hj; simp [(mem_erase.mp hj).1.symm]
    · intro x hx y hy eq; have h := congrArg (fun S : Finset (Fin n) => S.erase i) eq
      have nx : i∉({x} : Finset (Fin n)) := by simpa using (mem_erase.mp hx).1.symm
      have ny : i∉({y} : Finset (Fin n)) := by simpa using (mem_erase.mp hy).1.symm
      simpa [erase_eq_of_notMem nx,erase_eq_of_notMem ny] using h
    · intro S hs; obtain ⟨hk,hi⟩ := mem_filter.mp hs; have size := (mem_filter.mp hk).2
      obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp size; simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl
      · exact ⟨y,by simp [ne.symm],rfl⟩
      · exact ⟨x,by simp [ne],Finset.pair_comm ..⟩
    · intros; rfl
  have total := sum_le_sum (s := univ) fun i _ => localB i
  simp_rw [rep] at total; rw [sum_comm,← mul_sum] at total
  apply le_trans _ total; rw [mul_sum]; apply sum_le_sum; intro S hS
  have size := (mem_filter.mp hS).2; simp [size]

end BooleanCube
