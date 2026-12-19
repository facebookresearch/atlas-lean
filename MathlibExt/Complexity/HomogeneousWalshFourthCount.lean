/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Data.Finset.Powerset
import MathlibExt.Data.Finset.PowersetCardOverlap
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators symmDiff

private lemma charProduct {n : ℕ} (S T : Finset (Fin n)) (x : BoolCube n) :
    cubeChi n S x*cubeChi n T x=cubeChi n (S ∆ T) x := by
  have prod (U : Finset (Fin n)) : cubeChi n U x=∏ i,if i∈U then cubeVal (x i) else 1 := by
    simp [cubeChi]
  rw [prod,prod,prod,← prod_mul_distrib]; apply prod_congr rfl; intro i _
  by_cases h : i∈S <;> by_cases h' : i∈T <;> cases x i <;> simp [h,h',mem_symmDiff,cubeVal]

private lemma counts {n : ℕ} (S R : Finset (Fin n)) :
    (S ∆ R).card = (S \ R).card + (R.card-(S∩R).card) := by
  have dis : Disjoint (S \ R) (R \ S) := disjoint_left.mpr fun _ h e =>
    (mem_sdiff.mp e).2 (mem_sdiff.mp h).1
  rw [Finset.symmDiff_def,card_union_of_disjoint dis]
  have eq := card_sdiff_add_card_inter R S; rw [inter_comm R S] at eq; omega

/-- **Squared pair counts give the fourth moment of the complete homogeneous Walsh sum.**
Let $f$ be the sum of all characters $\chi_S$ with $|S| = k$ on $n$ signs, and take the
expectation under the uniform law on the cube (independent fair signs). For each mask $R$, let
$N(R)$ be the number of $k$-subsets $S$ for which $S\mathbin{\triangle}R$ also has size $k$.
Then the fourth moment $\mathbb{E}[f^4]$ equals $\sum_R N(R)^2$; $N(R) = 0$ when $|R|$ is
odd; and when $|R| = 2j$ with $j \le k$, $N(R) = \binom{2j}{j}\binom{n-2j}{k-j}$, a
binomial coefficient with lower index above its upper index being zero. The formula is stated
only for $j \le k$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 9.3(a), p. 270, which asks for a lower bound on this fourth
moment by counting even quadruples on a homogeneous level; the equality and the exact count for
each even mask are derived here. The Stirling estimate in part (b) is not claimed. -/
theorem homogeneous_walsh_fourth_count (n k : ℕ) :
    let A := (univ : Finset (Fin n)).powersetCard k
    let f := fun x : BoolCube n => ∑ S∈A,cubeChi n S x
    let N := fun R : Finset (Fin n) => (A.filter (fun S => (S ∆ R).card=k)).card
    (𝔼 x, (f x)^4)=∑ R : Finset (Fin n),(N R:ℝ)^2 ∧
      (∀ R, Odd R.card → N R=0) ∧ ∀ R j, R.card=2*j → j≤k →
        N R=(2*j).choose j*(n-2*j).choose (k-j) := by
  classical
  intro A f N
  have mem S : S∈A ↔ S.card=k := by simp [A,mem_powersetCard]
  have expand x : f x^2 = ∑ R,(N R:ℝ)*cubeChi n R x := by
    dsimp only [f,N]; rw [sq,sum_mul]; simp_rw [mul_sum,charProduct]
    have fiber R : ((A.filter (fun S => (S ∆ R).card=k)).card:ℝ)*cubeChi n R x=
        ∑ S∈A,if S ∆ R∈A then cubeChi n R x else 0 := by
      simp_rw [mem]; rw [← sum_filter,sum_const,nsmul_eq_mul]
    simp_rw [fiber]; rw [sum_comm (s := univ) (t := A)]; apply sum_congr rfl; intro S _
    let e := (show Function.Involutive (fun T : Finset (Fin n) => S ∆ T) from
        fun T => symmDiff_symmDiff_cancel_left _ _).toPerm _
    rw [← Equiv.sum_comp e (fun R => if S ∆ R∈A then cubeChi n R x else 0)]
    change _=∑ T : Finset (Fin n),if S ∆ (S ∆ T)∈A then cubeChi n (S ∆ T) x else 0
    simp
  have four : (𝔼 x, (f x)^4)=∑ R : Finset (Fin n),(N R:ℝ)^2 := by
    have pars := expect_sq_eq_sum_boolFourierCoeff_sq (fun x : BoolCube n => f x^2)
    simp_rw [show ∀ x,(f x^2)^2=f x^4 by intro; ring] at pars
    rw [pars]; apply sum_congr rfl; intro R _
    rw [show (fun x => f x^2)=_ from funext expand,boolFourierCoeff_sum_mul_cubeChi]
  have stat {R S} (h : S∈A.filter (fun S => (S ∆ R).card=k)) :
      R.card=2*(S∩R).card ∧ (S \ R).card=k-(S∩R).card := by
    obtain ⟨sa,sr⟩ := mem_filter.mp h; rw [mem] at sa; rw [counts] at sr
    have h₁ := card_sdiff_add_card_inter S R
    have h₂ := card_le_card (inter_subset_right (s₁ := S) (s₂ := R)); omega
  refine ⟨four,?_,?_⟩
  · intro R odd; apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr
    intro S h; obtain ⟨m,hm⟩ := odd; have := (stat h).1; omega
  · intro R j hr jk
    have filt : A.filter (fun S => (S ∆ R).card=k) = A.filter (fun S => (S∩R).card=j) := by
      apply filter_congr; intro S hs; rw [mem] at hs; rw [counts]
      have h₁ := card_sdiff_add_card_inter S R
      have h₂ := card_le_card (inter_subset_right (s₁ := S) (s₂ := R)); omega
    change (A.filter _).card=_
    rw [filt,card_filter_powersetCard_inter_eq_choose (subset_univ R) jk,hr,card_univ,
      Fintype.card_fin]

end BooleanCube
