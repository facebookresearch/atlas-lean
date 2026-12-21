/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import MathlibExt.InformationTheory.BinaryKrawtchoukOrthogonality
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset MathlibExt.InformationTheory
open scoped BigOperators

/-- **A unital Walsh level multiplier is positive exactly when its sphere masses are nonnegative.**
On the $n$-cube write $K_j(k)$ for the unnormalized binary Krawtchouk values. For a real level
multiplier $a_j$ with $a_0=1$, put $c_k=2^{-n}\sum_j a_j K_j(k)$. The operator sends $f$ to
$\sum_k c_k$ times the sum of $f$ over the radius-$k$ sphere, the $c_k$ are the unique such
coefficients, $\sum_k\binom nk c_k=1$, and the operator preserves constants. It is positive
precisely when all $c_k$ are nonnegative; then its transition probability to a specific site at
distance $k$ is $c_k$, and its probability of moving to distance $k$ is $\binom nk c_k$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 5.28, p. 137, asks about the character sums on a fixed level
and their generating function. The inverse positivity test for real unital level multipliers,
with unique probabilities of the Hamming-distance spheres, is proved here. -/
theorem markov_walsh_level_multipliers {n : ℕ} (a : Fin (n + 1) → ℝ) (unit : a 0 = 1) :
    let N := (2:ℝ)^n
    let level := fun S : Finset (Fin n) =>
      (⟨S.card,by simpa using Nat.lt_succ_of_le S.card_le_univ⟩ : Fin (n+1))
    let K := fun (j k : Fin (n+1)) => (Rat.castHom ℝ) ((binaryKrawtchouk n j).eval (k.val:ℚ))
    let c := fun k => (∑ j,a j*K j k)/N
    let T := fun (f : BoolCube n → ℝ) x => ∑ S,a (level S)*boolFourierCoeff n f S*cubeChi n S x
    let shell := fun k (f : BoolCube n → ℝ) x => ∑ y∈univ.filter (fun y => hammingDist x y=k),f y
    let positive := ∀ f,(∀ x,0≤f x) → ∀ x,0≤T f x
    (∀ f x,T f x=∑ k : Fin (n+1),c k*shell k.val f x) ∧
      ((∀ x,T (fun _ => 1) x=1) ∧ (positive ↔ ∀ k,0≤c k)) ∧
      (∑ k : Fin (n+1),(n.choose k.val:ℝ)*c k)=1 ∧
      ∀ v : Fin (n+1) → ℝ,(∀ f x,T f x=∑ k : Fin (n+1),v k*shell k.val f x) → v=c := by
  classical
  intro N level K c T shell positive
  let b := fun k : Fin (n+1) => (n.choose k.val:ℝ)
  have bp k : 0<b k := by dsimp only [b]; exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ k.isLt)
  have sym j k : b k*K j k=b j*K k j := by
    simpa only [b,K,map_mul,map_natCast] using
      congrArg (Rat.castHom ℝ) (choose_mul_eval_binaryKrawtchouk_comm n k.val j.val)
  have orth j l : (∑ k : Fin (n+1),b k*K j k*K l k)=if j=l then N*b j else 0 := by
    have h := sum_choose_mul_eval_binaryKrawtchouk_mul n j.val l.val
    rw [←Fin.sum_univ_eq_sum_range] at h
    have e := congrArg (Rat.castHom ℝ) h
    by_cases eq : j=l
    · subst l; simpa only [K,b,N,map_sum,map_mul,map_natCast,map_pow,map_ofNat,ite_true] using e
    · simpa only [K,b,N,map_sum,map_mul,map_natCast,ite_eq_right eq,
        ite_eq_right (fun h => eq (Fin.ext h)),map_zero] using e
  have inv l : (∑ k,c k*K k l)=a l := by
    have r j : (∑ k,K j k*K k l)*b l=(if j=l then N*b j else 0) := by
      rw [←orth j l,sum_mul]; apply sum_congr rfl; intro k _
      linear_combination K j k*sym k l
    have nz : N≠0 := by dsimp [N]; positivity
    have dual j : (∑ k,K j k*K k l)=if j=l then N else 0 := by
      apply mul_right_cancel₀ (bp l).ne'; rw [r]; split_ifs with e
      · subst l; rfl
      · rw [zero_mul]
    dsimp only [c]; simp_rw [div_mul_eq_mul_div,sum_mul,mul_assoc]; rw [←sum_div,sum_comm]
    simp_rw [←mul_sum,dual,mul_ite,mul_zero]; simp [nz]
  have rep f x : T f x=∑ k : Fin (n+1),c k*shell k.val f x := by
    have term k : shell k.val f x=∑ S,boolFourierCoeff n f S*(K k (level S)*cubeChi n S x) := by
      dsimp only [shell]; conv_lhs => enter [2,y]; rw [←sum_boolFourierCoeff_mul_cubeChi f y]
      rw [sum_comm]; apply sum_congr rfl; intro S _; rw [←mul_sum,sum_cubeChi_hammingDist]
    dsimp only [T]; simp_rw [term,mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro S _
    simp_rw [show ∀ k,c k*(boolFourierCoeff n f S*(K k (level S)*cubeChi n S x))=
      (c k*K k (level S))*(boolFourierCoeff n f S*cubeChi n S x) from
        fun k => by ring,←sum_mul,inv]; ring
  have one x : T (fun _ => 1) x=1 := by dsimp only [T]; simp [boolFourierCoeff_const,level,unit]
  let z : BoolCube n := fun _ => true
  have nonempty (k : Fin (n+1)) : ∃ y : BoolCube n,hammingDist z y=k.val := by
    obtain ⟨S,_,hs⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n)))
      (show k.val≤univ.card by simpa using Nat.le_of_lt_succ k.isLt)
    refine ⟨fun i => decide (i∉S),?_⟩; simpa [z,hammingDist] using hs
  have delta (k : Fin (n+1)) (y : BoolCube n) (hy : hammingDist z y=k.val) (l : Fin (n+1)) :
      shell l.val (fun x => if x=y then 1 else 0) z=if l=k then 1 else 0 := by
    dsimp only [shell]; simp [hy,Fin.ext_iff,eq_comm]
  have act (v : Fin (n+1) → ℝ) (hyp : ∀ f x,T f x=∑ k : Fin (n+1),v k*shell k.val f x) k :
      T (fun x => if x=(nonempty k).choose then 1 else 0) z=v k := by
    rw [hyp]; simp_rw [delta k _ (nonempty k).choose_spec,mul_ite,mul_one,mul_zero]; simp
  refine ⟨rep,⟨one,⟨?_,?_⟩⟩,?_,?_⟩
  · intro pos k; rw [←act c rep k]; exact pos _ (fun x => by split_ifs <;> norm_num) _
  · intro mass f pos x; rw [rep]
    exact sum_nonneg fun k _ => mul_nonneg (mass _) (sum_nonneg fun y _ => pos y)
  · have z0 : ∀ k : Fin (n+1),K k 0=b k := by
      intro k; have eq := eval_binaryKrawtchouk_eq_sum n k.val (∅ : Finset (Fin n))
      simpa [K,b] using congrArg (Rat.castHom ℝ) eq
    simpa only [z0,mul_comm (c _) (b _),unit] using inv 0
  · intro v h; funext k; exact (act v h k).symm.trans (act c rep k)

end BooleanCube
