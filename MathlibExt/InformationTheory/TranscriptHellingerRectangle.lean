/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Real

private def mass (A B : Bool → List (Bool × Bool) → Bool → ℝ) (i j : Bool) (n : ℕ) :=
  Nat.rec (motive := fun k => List (Bool × Bool) → (Fin k → Bool × Bool) → ℝ)
    (fun _ _ => 1) (fun _ r h w => (A i h (w 0).1 * B j h (w 0).2)*r (w 0::h) (Fin.tail w)) n

private lemma mass_succ A B i j n h (w : Fin (n + 1) → Bool × Bool) :
    mass A B i j (n+1) h w =
      (A i h (w 0).1 * B j h (w 0).2) * mass A B i j n (w 0::h) (Fin.tail w) := rfl

/-- **Interactive bit transcripts satisfy Hellinger cut-and-paste.**
In each of $n$ rounds two participants independently draw their outgoing bits given the
public history and their respective private inputs. Fix two alternatives for each input,
labeled by bits. Let $P_{ij}$ be the resulting transcript law. The squared Hellinger distance
on the diagonal $(00,11)$ equals that on $(01,10)$. The sum of squared distances along
$(00,10)$ and $(01,11)$ is at most twice the diagonal squared distance. Here squared
Hellinger distance sums squared differences of square-root masses, without a factor of one
half. The history lists the latest bit pair first; zero transition weights are allowed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part I, Exercise I.41(a–b), pp. 182–183. The exercise asks for Hellinger
cut-and-paste and the companion distance bound for interactive protocols. The finite
simultaneous-bit recursion, normalization and both conclusions with squared Hellinger distance
are proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem transcript_hellinger_rectangle (n : ℕ) (A B : Bool → List (Bool × Bool) → Bool → ℝ)
    (a0 : ∀ i h b, 0 ≤ A i h b) (b0 : ∀ i h b, 0 ≤ B i h b)
    (an : ∀ i h, ∑ b, A i h b = 1) (bn : ∀ i h, ∑ b, B i h b = 1) :
    let P := fun i j => Nat.rec (motive := fun k => List (Bool × Bool) → (Fin k → Bool × Bool) → ℝ)
      (fun _ _ => 1)
      (fun _ r h w => (A i h (w 0).1 * B j h (w 0).2) * r (w 0 :: h) (Fin.tail w)) n []
    let H := fun i j k l => ∑ w, (√(P i j w) - √(P k l w)) ^ 2
    (∀ i j, ∑ w, P i j w = 1) ∧ H false false true true = H false true true false ∧
      H false false true false + H false true true true ≤ 2 * H false false true true := by
  classical
  intro P H
  have pos i j k h w : 0 ≤ mass A B i j k h w := by
    induction k generalizing h with
    | zero => exact zero_le_one
    | succ k ih => exact mul_nonneg (mul_nonneg (a0 _ _ _) (b0 _ _ _)) (ih _ _)
  have norm i j k h : ∑ w, mass A B i j k h w=1 := by
    induction k generalizing h with
    | zero => simp [mass]
    | succ k ih =>
      let e := Fin.consEquiv (fun _ : Fin (k+1) => Bool × Bool)
      rw [← e.sum_comp (fun w => mass A B i j (k+1) h w),Fintype.sum_prod_type]
      change (∑ x : Bool × Bool, ∑ w, (A i h x.1*B j h x.2)*mass A B i j k (x::h) w)=1
      simp_rw [← mul_sum,ih,mul_one]; rw [Fintype.sum_prod_type]; simp_rw [← mul_sum,bn,mul_one,an]
  have rect k h w : mass A B false false k h w*mass A B true true k h w =
      mass A B false true k h w*mass A B true false k h w := by
    induction k generalizing h with
    | zero => rfl
    | succ k ih =>
      simp only [mass_succ]
      linear_combination (A false h (w 0).1*B false h (w 0).2*
        A true h (w 0).1*B true h (w 0).2)*(ih (w 0::h) (Fin.tail w))
  have factor w : √(P false false w)*√(P true true w)=√(P false true w)*√(P true false w) := by
    change √(mass A B false false n [] w)*√(mass A B true true n [] w)=
      √(mass A B false true n [] w)*√(mass A B true false n [] w)
    rw [← sqrt_mul (pos _ _ _ _ _),← sqrt_mul (pos false true n [] w),rect]
  let aff := fun i j k l => ∑ w, √(P i j w)*√(P k l w)
  have expand i j k l : H i j k l=2-2*aff i j k l := by
    have e w : (√(P i j w)-√(P k l w))^2=P i j w+P k l w-2*(√(P i j w)*√(P k l w)) := by
      nlinarith [sq_sqrt (show 0≤P i j w from pos _ _ _ _ _),
        sq_sqrt (show 0≤P k l w from pos _ _ _ _ _)]
    dsimp only [H]
    simp_rw [e,sum_sub_distrib,sum_add_distrib,← mul_sum]
    change (∑ w,mass A B i j n [] w)+(∑ w,mass A B k l n [] w)-2*aff i j k l=_
    rw [norm,norm]
    ring
  have side w : 2*(√(P false false w)*√(P true true w)) ≤
      √(P false false w)*√(P true false w)+√(P false true w)*√(P true true w) := by
    let a := √(P false false w)
    let b := √(P true false w)
    let c := √(P false true w)
    let d := √(P true true w)
    have r : a*d=c*b := factor w
    have h : (a*b+c*d)^2-(2*(a*d))^2=(a*b-c*d)^2 := by linear_combination -4*a*d*r
    apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
      (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)))
    change (2*(a*d))^2 ≤ (a*b+c*d)^2; nlinarith [sq_nonneg (a*b-c*d)]
  refine ⟨fun i j => norm i j n [],?_,?_⟩
  · rw [expand,expand]; dsimp only [aff]; simp_rw [factor]
  · have h := sum_le_sum (s := univ) fun w _ => side w; rw [← mul_sum,sum_add_distrib] at h
    rw [expand,expand,expand]; dsimp only [aff]; linarith

end InformationTheory
