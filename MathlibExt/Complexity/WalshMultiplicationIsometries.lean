/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators symmDiff

private lemma chiProduct {n : ℕ} (S T : Finset (Fin n)) (x : BoolCube n) :
    cubeChi n S x * cubeChi n T x = cubeChi n (S ∆ T) x := by
  have all (U : Finset (Fin n)) : cubeChi n U x = ∏ i, if i ∈ U then cubeVal (x i) else 1 := by
    simp [cubeChi,prod_ite_mem]
  simp_rw [all]; rw [← prod_mul_distrib]; apply prod_congr rfl; intro i _
  by_cases h : i ∈ S <;> by_cases k : i ∈ T <;> simp [mem_symmDiff,h,k]

/-- **The isometric spectral one-norm multipliers are exactly the signed Walsh characters.**
Let $n \ge 0$ and consider real functions on the cube $\{-1,1\}^n$. For a set
$S \subseteq \{1,\dots,n\}$ let $\chi_S(x)=\prod_{i\in S} x_i$, and for a real function $g$ on
the cube put
$A(g)=\sum_{S\subseteq\{1,\dots,n\}} \left|2^{-n}\sum_{x\in\{-1,1\}^n} g(x)\chi_S(x)\right|$,
the sum of the absolute values of its uniformly averaged Walsh coefficients. Let $f$ be a real
function on the cube and write $fg$ for the pointwise product. Then:
* for every real $C$, the inequality $A(fg)\le C\,A(g)$ holds for every real function $g$ on
  the cube if and only if $A(f)\le C$; in particular the least such $C$ is $A(f)$;
* $A(fg)=A(g)$ holds for every real function $g$ on the cube if and only if there are a set $S$
  and a real $a$ with $|a|=1$ such that $f(x)=a\,\chi_S(x)$ for every $x$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 3.6, p. 86, which asks for the spectral one-norm product
inequality for real binary-cube scores. The sharp multiplier bound and the classification of
isometric real multipliers as signed characters are proved here. -/
theorem walsh_multiplication_isometries {n : ℕ} (f : BoolCube n → ℝ) :
    let A := fun g : BoolCube n → ℝ => ∑ S, |boolFourierCoeff n g S|
    (∀ C : ℝ, (∀ g, A (fun x => f x*g x) ≤ C*A g) ↔ A f ≤ C) ∧
      ((∀ g, A (fun x => f x*g x) = A g) ↔
        ∃ S : Finset (Fin n), ∃ a : ℝ, |a|=1 ∧ f = fun x => a*cubeChi n S x) := by
  classical
  intro A
  let c := boolFourierCoeff n
  have hom (g : BoolCube n → ℝ) (a : ℝ) : A (fun x => a*g x) = |a| * A g := by
    dsimp only [A]; simp_rw [boolFourierCoeff_const_mul,abs_mul,← mul_sum]
  have perm (g : BoolCube n → ℝ) (S T : Finset (Fin n)) :
      c (fun x => cubeChi n S x*g x) T = c g (S ∆ T) := by
    dsimp only [c]; simp_rw [boolFourierCoeff_eq_expect,← chiProduct]; apply expect_congr rfl
    intro x _; ring
  have shift (g : BoolCube n → ℝ) (S : Finset (Fin n)) : A (fun x => cubeChi n S x*g x) = A g := by
    let e : Finset (Fin n) ≃ Finset (Fin n) := (show Function.Involutive (fun T => S ∆ T) from
      fun T => symmDiff_symmDiff_cancel_left ..).toPerm
    change (∑ T, |c _ T|) = ∑ T, |c g T|
    simp_rw [perm]; exact Fintype.sum_equiv e _ _ fun _ => rfl
  have one : A (fun _ => 1) = 1 := by
    simp [A,boolFourierCoeff_const,apply_ite abs]
  have mult (g : BoolCube n → ℝ) : A (fun x => f x*g x) ≤ A f*A g := by
    have coef T : c (fun x => f x*g x) T = ∑ S, c f S*c g (S ∆ T) := by
      have eq x : f x*g x*cubeChi n T x = ∑ S,c f S * (g x*cubeChi n (S ∆ T) x) := by
        conv_lhs => rw [← sum_boolFourierCoeff_mul_cubeChi f x]
        simp_rw [sum_mul, ← chiProduct]; apply sum_congr rfl; intro S _; dsimp [c]; ring
      change (boolFourierCoeff n _ T) = _; rw [boolFourierCoeff_eq_expect]; simp_rw [eq]
      rw [expect_sum_comm]; simp_rw [← mul_expect]; apply sum_congr rfl; intro S _
      rw [show c g (S ∆ T) = _ from boolFourierCoeff_eq_expect ..]
    change (∑ T, |c _ T|) ≤ _
    simp_rw [coef]; apply le_trans (sum_le_sum fun T _ => abs_sum_le_sum_abs _ _)
    simp_rw [abs_mul]; rw [sum_comm]; simp_rw [←mul_sum]
    rw [sum_mul]; apply sum_le_sum; intro S _
    have e := shift g S; change (∑ T, |c _ T|) = _ at e; simp_rw [perm] at e; rw [e]
  refine ⟨?_,?_⟩
  · intro C; constructor
    · intro h; simpa [one] using h (fun _ => 1)
    · intro h g
      exact (mult g).trans (mul_le_mul_of_nonneg_right h (sum_nonneg fun _ _ => abs_nonneg _))
  · constructor
    · intro iso
      have norm : A f = 1 := by simpa [one] using iso (fun _ => 1)
      have sign x : |f x| = 1 := by
        let d := fun y : BoolCube n => if y=x then (1:ℝ) else 0
        have eq : (fun y => f y*d y) = fun y => f x*d y := by
          funext y; by_cases e : y=x <;> simp [d,e]
        have nz : A d ≠ 0 := by
          intro zero; have van := (sum_eq_zero_iff_of_nonneg fun S _ => abs_nonneg (c d S)).mp zero
          have atx := sum_boolFourierCoeff_mul_cubeChi d x
          have all S : boolFourierCoeff n d S = 0 := abs_eq_zero.mp (van S (mem_univ _))
          simp [all,d] at atx
        have h := iso d; rw [eq,hom] at h; exact (mul_eq_right₀ nz).mp h
      have p2 : (∑ S, |c f S|^2) = 1 := by
        simp_rw [sq_abs]; rw [← expect_sq_eq_sum_boolFourierCoeff_sq]
        simp_rw [← sq_abs (f _),sign]; simp
      have bound S : |c f S| ≤ 1 :=
        norm ▸ single_le_sum (s := univ) (fun T _ => abs_nonneg (c f T)) (mem_univ S)
      have nn S : 0 ≤ |c f S| * (1-|c f S|) := mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (bound _))
      have van : (∑ S, |c f S| * (1-|c f S|))=0 := by
        simp_rw [mul_sub,mul_one,← sq,sum_sub_distrib,p2]
        exact sub_eq_zero.mpr norm
      have all S := (sum_eq_zero_iff_of_nonneg fun T _ => nn T).mp van S (mem_univ _)
      obtain ⟨S,hs⟩ : ∃ S, c f S ≠ 0 := by
        by_contra! h; change (∑ S, |c f S|)=1 at norm; simp [h] at norm
      have unit := sub_eq_zero.mp ((mul_eq_zero.mp (all S)).resolve_left (abs_ne_zero.mpr hs))
      refine ⟨S,c f S,unit.symm,funext fun x => ?_⟩
      have rest := sum_erase_add (s := univ) (fun T => |c f T|) (mem_univ S)
      change (∑ T,|c f T|)=1 at norm; rw [norm,←unit] at rest
      have other := (sum_eq_zero_iff_of_nonneg fun T _ => abs_nonneg (c f T)).mp
        (show (∑ T∈univ.erase S,|c f T|)=0 by linarith)
      rw [← sum_boolFourierCoeff_mul_cubeChi f x,sum_eq_single S]
      · intro T _ ne; change c f T * _ = 0
        rw [abs_eq_zero.mp (other T (mem_erase.mpr ⟨ne,mem_univ _⟩)),zero_mul]
      · simp
    · rintro ⟨S,a,ha,rfl⟩ g
      simp_rw [mul_assoc,hom,ha,one_mul,shift]

end BooleanCube
