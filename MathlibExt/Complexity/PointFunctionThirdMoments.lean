/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

private lemma card_cubic {I : Type*} (A : Finset I) (t : ℝ) :
    (∑ S ∈ A.powerset, (t + S.card) ^ 3) = (2 : ℝ) ^ A.card *
      ((t + A.card / 2) ^ 3 + 3 * (t + A.card / 2) * A.card / 4) := by
  classical
  induction A using Finset.induction_on generalizing t with
  | empty => simp
  | @insert i A hi ih =>
    rw [sum_powerset_insert hi, card_insert_of_notMem hi]
    have e : (∑ S ∈ A.powerset, (t + ((insert i S).card : ℝ)) ^ 3) =
        ∑ S ∈ A.powerset, (t + 1 + S.card) ^ 3 := by
      apply sum_congr rfl; intro S hS
      rw [card_insert_of_notMem (fun h => hi (mem_powerset.mp hS h))]; push_cast; ring
    rw [e, ih, ih, pow_succ]; push_cast; ring

/-- **The third sensitivity and spectral moments disagree for a single exceptional input.**
On the Boolean $n$-cube let $f$ equal $-1$ at one prescribed vertex and $1$ elsewhere.
Let $s(x)$ be the number of coordinates whose flip changes $f(x)$. The third sensitivity
moment, the average of $s(x)^3$ over all $2^n$ points $x$, is $(n^3+n)/2^n$. The third
spectral moment is $\sum_{S\subseteq[n]}|S|^3\hat f(S)^2$, where
$\hat f(S)=2^{-n}\sum_x f(x)\chi_S(x)$ is the uniformly normalised Walsh coefficient, with
$\chi_S$ the $\pm1$-valued Walsh character of $S$; it is
the ordinary third moment of $|S|$ under the squared Fourier weights, and it equals
$(n^3+3n^2)/2^{n+1}$. The first exceeds the second by $n(n-1)(n-2)/2^{n+1}$, so the two
moments agree for $n=0,1,2$, and the first is strictly larger for every $n\ge3$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.20, p. 62, which asks whether the third sensitivity moment
equals the third spectral degree moment for signs on the uniform cube. The single-exception
family and the exact gap in each dimension are proved here; the separate second-moment question
is not claimed. -/
theorem point_function_third_moments {n : ℕ} (a : BoolCube n) :
    let f := fun x : BoolCube n => if x = a then (-1 : ℝ) else 1
    let s := fun x => ∑ i : Fin n, if f (flipCoord x i) ≠ f x then (1 : ℝ) else 0
    let loc := 𝔼 x, (s x) ^ 3
    let spec := ∑ S : Finset (Fin n), (S.card : ℝ)^3 * boolFourierCoeff n f S ^ 2
    loc = ((n : ℝ)^3 + n) / 2^n ∧ spec = ((n : ℝ)^3 + 3*n^2) / 2^(n+1) ∧
      loc - spec = (n : ℝ)*(n-1)*(n-2)/2^(n+1) ∧ (3 ≤ n → spec < loc) := by
  classical
  intro f s loc spec
  let nbr := fun i => flipCoord a i
  have inj : Function.Injective nbr := by
    intro i j eq; by_contra ne
    have e := congrFun eq i
    simp [nbr,flipCoord_apply_of_ne a ne] at e
  let N := (univ : Finset (Fin n)).image nbr
  have na : a ∉ N := by simp [N,nbr,flipCoord_ne_self]
  have flip (x : BoolCube n) (i : Fin n) : flipCoord x i = a ↔ x = nbr i :=
    ⟨fun e => by simpa [nbr] using congrArg (flipCoord · i) e,
      fun e => by rw [e]; simp [nbr]⟩
  have ss x : s x ^ 3 = (if x = a then (n : ℝ)^3 else 0) + (if x ∈ N then 1 else 0) := by
    by_cases eq : x = a
    · subst x; norm_num [s,f,flipCoord_ne_self,na]
    · have sx : s x = if x ∈ N then (1 : ℝ) else 0 := by
        dsimp only [s,f]; simp only [eq,ite_false,ne_eq,ite_eq_right_iff]
        by_cases hx : x ∈ N
        · obtain ⟨j, _, rfl⟩ := mem_image.mp hx
          norm_num [hx, flip, inj.eq_iff, eq_comm]
        · have none i : flipCoord x i ≠ a := fun h =>
            hx (mem_image.mpr ⟨i,mem_univ _, ((flip x i).mp h).symm⟩)
          simp [hx,none]
      rw [sx]; split_ifs <;> simp_all
  have hl : loc = ((n : ℝ)^3 + n) / 2^n := by
    dsimp only [loc]; rw [expect_eq_sum_div_two_pow]; simp_rw [ss, sum_add_distrib]
    simp [N,card_image_of_injective _ inj]
  let c := fun S => boolFourierCoeff n f S
  have cs S (ne : S ≠ ∅) : c S = -2 * cubeChi n S a / 2^n := by
    dsimp [c]; rw [boolFourierCoeff_eq_sum_div_two_pow]; congr 1
    have e x : f x * cubeChi n S x = cubeChi n S x - (if x=a then 2*cubeChi n S a else 0) := by
      by_cases hx : x = a <;> simp [f,hx]; ring
    simp_rw [e,sum_sub_distrib,sum_cubeChi_eq_ite]; simp [ne]
  have term S : (S.card : ℝ)^3 * c S^2 = (4/(2:ℝ)^(2*n)) * (S.card : ℝ)^3 := by
    rcases eq_or_ne S ∅ with rfl|ne
    · simp
    · rw [cs S ne,div_pow,mul_pow,show cubeChi n S a ^ 2 = 1 by rw [sq,cubeChi_mul_self],
        show (2:ℝ)^(2*n)=((2:ℝ)^n)^2 by rw [mul_comm,pow_mul]]; ring
  have hs : spec = ((n : ℝ)^3+3*n^2)/2^(n+1) := by
    change (∑ S, (S.card : ℝ)^3*c S^2) = _
    simp_rw [term,← mul_sum]; rw [← powerset_univ]
    have z := card_cubic (univ : Finset (Fin n)) 0
    simp only [zero_add,card_univ,Fintype.card_fin] at z
    rw [z,pow_succ,show (2:ℝ)^(2*n)=((2:ℝ)^n)^2 by rw [mul_comm,pow_mul]]
    field_simp; ring
  have diff : loc-spec=(n:ℝ)*(n-1)*(n-2)/2^(n+1) := by rw [hl,hs,pow_succ]; ring
  refine ⟨hl,hs,diff,fun hn => sub_pos.mp (diff ▸ ?_)⟩
  have nb : (3:ℝ)≤n := by exact_mod_cast hn
  exact div_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by positivity)

end BooleanCube
