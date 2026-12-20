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

/-- **First and second rejected-input moments identify disjoint conjunction blocks and literals.**
Take $k$ blocks of bits of positive widths $m_i$, read as signs (true $= +1$, false $= -1$), and
one accepting pattern $z_i$ per block. Start from independent fair signs, i.e. a uniformly
sampled input string, and condition on every block differing from its accepting pattern
(rejection by the disjunction of the clauses "block $i$ equals $z_i$"). This conditional law is
a probability distribution giving mass $1/\prod_i (2^{m_i}-1)$ to each rejected string and $0$
to every other string. Under it, a bit in block $i$ has mean equal to minus its accepting
sign divided by $2^{m_i}-1$; any two distinct bits of the same block have nonzero covariance;
and for two distinct blocks the expectation of $g(\text{block } i)\,t(\text{block } h)$ is
the product of the expectations, for arbitrary real functions $g$ and $t$. Thus pair
covariances detect common block membership, and the first moments determine the accepting
signs.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 4.8, p. 108, asks about the spectral one-norm of a read-once
disjunction with equal-width terms. The inverse block and literal identification from first and
second conditional moments on rejected inputs, including unequal positive widths and arbitrary
literal signs, is proved here. -/
theorem read_once_rejected_bit_moments {k : ℕ} (m : Fin k → ℕ) (size : ∀ i, 0 < m i)
    (z : (i : Fin k) → BoolCube (m i)) :
    let N := fun i => (2:ℝ)^(m i)-1
    let p := fun i (u : BoolCube (m i)) => if u=z i then (0:ℝ) else 1/N i
    let P := fun (x : (i : Fin k) → BoolCube (m i)) => ∏ i,p i (x i)
    let E := fun (f : ((i : Fin k) → BoolCube (m i)) → ℝ) => ∑ x,P x*f x
    let X := fun i (j : Fin (m i)) (x : (i : Fin k) → BoolCube (m i)) => cubeVal (x i j)
    ((∑ x,P x)=1 ∧ ∀ x,P x=if ∀ i,x i≠z i then 1/(∏ i,N i) else 0) ∧
      (∀ i j,E (X i j)= -cubeVal (z i j)/N i) ∧
      (∀ i j l,j≠l → E (fun x => X i j x*X i l x)≠E (X i j)*E (X i l)) ∧
      ∀ i h,i≠h → ∀ (g : BoolCube (m i) → ℝ) (t : BoolCube (m h) → ℝ),
        E (fun x => g (x i)*t (x h))=E (fun x => g (x i))*E (fun x => t (x h)) := by
  classical
  intro N p P E X
  have np i : 0<N i := sub_pos.mpr (one_lt_pow₀ (by norm_num) (size i).ne')
  let M := fun i (g : BoolCube (m i) → ℝ) => ∑ x,p i x*g x
  have deleted i g : M i g=((∑ x,g x)-g (z i))/N i := by
    dsimp only [M,p]; rw [←sum_erase_add _ _ (mem_univ (z i)),←sum_erase_add _ g (mem_univ (z i))]
    simp only [ite_true,zero_mul,add_zero,add_sub_cancel_right]; rw [sum_div]; apply sum_congr rfl
    intro x hx; rw [ite_eq_right (ne_of_mem_erase hx)]; ring
  have norm i : M i (fun _ => 1)=1 := by
    rw [deleted]
    simp only [sum_const,card_univ,card_boolCube,nsmul_eq_mul,mul_one,Nat.cast_pow,Nat.cast_ofNat]
    exact div_self (np i).ne'
  have law : (∑ x,P x)=1 := by
    dsimp only [P]; rw [←Fintype.prod_sum]; have v i : (∑ x,p i x)=1 := by simpa [M] using norm i
    simp_rw [v]; simp
  have factor (g : (i : Fin k) → BoolCube (m i) → ℝ) :
      E (fun x => ∏ i,g i (x i))=∏ i,M i (g i) := by
    dsimp only [E,P,M]; simp_rw [←prod_mul_distrib]
    exact (Fintype.prod_sum (fun i y => p i y*g i y)).symm
  let H := fun i (g : BoolCube (m i) → ℝ) => (Pi.mulSingle i g : (j : Fin k) → BoolCube (m j) → ℝ)
  have repr i (g : BoolCube (m i) → ℝ) (x : (j : Fin k) → BoolCube (m j)) :
      (∏ j,H i g j (x j))=g (x i) := by
    rw [prod_eq_single i]; · simp [H]
    · intro j _ ne; simp [H,Pi.mulSingle_eq_of_ne ne]
    · simp
  have value i g : (∏ j,M j (H i g j))=M i g := by
    rw [prod_eq_single i]; · simp [H]
    · intro j _ ne; rw [show H i g j=1 from Pi.mulSingle_eq_of_ne ne _]; exact norm j
    · simp
  have site i (g : BoolCube (m i) → ℝ) : E (fun x => g (x i))=M i g := by
    simp_rw [←repr i g,factor,value]
  have sing i (j : Fin (m i)) : M i (fun x => cubeVal (x j))= -cubeVal (z i j)/N i := by
    rw [deleted]; have chi := sum_cubeChi_eq_ite (n := m i) {j}
    simp only [cubeChi_singleton,Finset.singleton_ne_empty,ite_false] at chi
    rw [chi,zero_sub]
  refine ⟨⟨law,?_⟩,fun i j => (site i _).trans (sing i j),?_,?_⟩
  · intro x; by_cases ok : ∀ i,x i≠z i
    · simp [P,p,ok]
    · obtain ⟨i,hit⟩ := not_forall.mp ok; rw [ite_eq_right ok]
      apply prod_eq_zero (mem_univ i); simp [p,not_not.mp hit]
  · intro i j l ne
    change E (fun x => (fun y : BoolCube (m i) => cubeVal (y j)*cubeVal (y l)) (x i))≠_
    rw [site i (fun y => cubeVal (y j)*cubeVal (y l)),deleted]
    have chi : (∑ y : BoolCube (m i),cubeVal (y j)*cubeVal (y l))=0 := by
      simpa [cubeChi,ne] using sum_cubeChi_eq_ite (n := m i) {j,l}
    dsimp only [X]; rw [site i (fun y => cubeVal (y j)),site i (fun y => cubeVal (y l)),
      sing,sing,chi,zero_sub]; intro eq
    have nz (b : Bool) : cubeVal b≠0 := by cases b <;> norm_num
    field_simp [(np i).ne'] at eq
    have signs : cubeVal (z i j)*cubeVal (z i l)≠0 := mul_ne_zero (nz _) (nz _)
    apply signs
    by_contra no
    rcases lt_or_gt_of_ne no with neg|pos
    · nlinarith only [eq,np i,mul_neg_of_pos_of_neg (np i) neg]
    · nlinarith only [eq,np i,mul_pos (np i) pos]
  · intro i h ne g t
    let G := fun j (y : BoolCube (m j)) => H i g j y*H h t j y
    have input (x : (j : Fin k) → BoolCube (m j)) : (∏ j,G j (x j))=g (x i)*t (x h) := by
      dsimp only [G]; rw [prod_mul_distrib,repr,repr]
    have out j : M j (G j)=M j (H i g j)*M j (H h t j) := by
      by_cases eq : j=i
      · subst j; simp only [G,H,Pi.mulSingle_eq_of_ne ne,Pi.one_apply,mul_one]
        rw [show M i 1=1 from norm i,mul_one]
      · simp only [G,H,Pi.mulSingle_eq_of_ne eq,Pi.one_apply,one_mul]
        rw [show M j 1=1 from norm j,one_mul]
    simp_rw [←input,factor,out,prod_mul_distrib,value,site]

end BooleanCube
