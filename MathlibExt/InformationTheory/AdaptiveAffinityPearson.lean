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

open Real Finset

private def path {X : Type*} (W : List X → X → ℝ) (n : ℕ) :=
  Nat.rec (motive := fun k => List X → (Fin k → X) → ℝ) (fun _ _ => 1)
    (fun _ r h x => W h (x 0)*r (x 0::h) (Fin.tail x)) n

private lemma path_succ {X : Type*} (W : List X → X → ℝ) n h (x : Fin (n + 1) → X) :
    path W (n+1) h x = W h (x 0)*path W n (x 0::h) (Fin.tail x) := rfl

private lemma accumulate {X : Type*} [Fintype X] (W : List X → X → ℝ) (b : ℕ → ℝ)
    (wp : ∀ h x, 0 ≤ W h x) (bound : ∀ h, (∑ x, W h x) ≤ b h.length) (bp : ∀ i, 0 ≤ b i)
    (n : ℕ) (h : List X) : (∑ x, path W n h x) ≤ ∏ i : Fin n, b (h.length + i.val) := by
  classical
  induction n generalizing h with
  | zero => simp [path]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => X)).sum_comp (path W (n+1) h),
      Fintype.sum_prod_type,Fin.prod_univ_succ]
    change (∑ x,∑ y,W h x*path W n (x::h) y) ≤ _; simp_rw [← mul_sum]
    calc _ ≤ ∑ x, W h x*∏ i : Fin n, b ((x::h).length+i.val) :=
           sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (ih _) (wp _ _)
         _ = (∑ x, W h x)*∏ i : Fin n,b (h.length+i.succ.val) := by
           simp only [List.length_cons,Fin.val_succ]
           simp_rw [show ∀ j : ℕ,h.length+1+j=h.length+(j+1) by omega,← sum_mul]
         _ ≤ _ := by
           simpa using mul_le_mul_of_nonneg_right (bound h)
             (prod_nonneg fun i _ => bp (h.length+i.succ.val))

private lemma pathNorm {X : Type*} [Fintype X] (W : List X → X → ℝ)
    (norm : ∀ h, ∑ x, W h x = 1) (n : ℕ) (h : List X) : ∑ x, path W n h x = 1 := by
  classical
  induction n generalizing h with
  | zero => simp [path]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => X)).sum_comp (path W (n+1) h),Fintype.sum_prod_type]
    change (∑ x,∑ y,W h x*path W n (x::h) y)=1; simp_rw [← mul_sum,ih,mul_one,norm]

/-- **Conditional affinities and Pearson factors accumulate along an adaptive path.**
Two finite-alphabet sequential laws use probability rows $K(h,\cdot)$ and $L(h,\cdot)$
after each history $h$, with $L$ strictly positive. Suppose the row affinity
$\sum_x\sqrt{K(h,x)L(h,x)}$ is at most $a_j$, and the row second likelihood moment
$\sum_x K(h,x)^2/L(h,x)$ is at most $b_j$, at every history of length $j$. For nonnegative
bounds $a_j,b_j$, the affinity of the two $n$-step laws is at most $\prod_{j<n}a_j$, and
one plus their Pearson divergence is at most $\prod_{j<n}b_j$. The rows may depend on the
whole history; lists store the most recent letter first. The result includes the empty path.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part I, Exercise I.42(b), p. 183. The exercise asks for bounds using suprema
of one-step Hellinger affinities and Pearson factors. The finite-history formulation with
prescribed stage bounds, normalized recursive laws and the empty path is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem adaptive_affinity_pearson {X : Type*} [Fintype X] (K L : List X → X → ℝ)
    (kp : ∀ h x, 0 ≤ K h x) (lp : ∀ h x, 0 < L h x) (kn : ∀ h, ∑ x, K h x = 1)
    (ln : ∀ h, ∑ x, L h x = 1) (a b : ℕ → ℝ) (ap : ∀ j, 0 ≤ a j) (bp : ∀ j, 0 ≤ b j)
    (aff : ∀ h, (∑ x, √(K h x * L h x)) ≤ a h.length)
    (mom : ∀ h, (∑ x, (K h x) ^ 2 / L h x) ≤ b h.length)
    (n : ℕ) :
    let P := fun (W : List X → X → ℝ) => Nat.rec (motive := fun k => List X → (Fin k → X) → ℝ)
      (fun _ _ => 1) (fun _ r h x => W h (x 0) * r (x 0 :: h) (Fin.tail x)) n []
    (∑ x, √(P K x * P L x)) ≤ ∏ i : Fin n, a i.val ∧
      1 + (∑ x, (P K x - P L x) ^ 2 / P L x) ≤ ∏ i : Fin n, b i.val := by
  classical
  intro P
  have pos k h x : 0<path L k h x := by
    induction k generalizing h with
    | zero => exact one_pos
    | succ k ih => exact mul_pos (lp _ _) (ih _ _)
  have r1 k h x : √(path K k h x*path L k h x)=path (fun h x => √(K h x*L h x)) k h x := by
    induction k generalizing h with
    | zero => simp [path]
    | succ k ih => simp only [path_succ,mul_mul_mul_comm (K h _) _ (L h _) _,
        sqrt_mul (mul_nonneg (kp _ _) (lp _ _).le),ih]
  have r2 k h x : (path K k h x)^2/path L k h x=path (fun h x => (K h x)^2/L h x) k h x := by
    induction k generalizing h with
    | zero => simp [path]
    | succ k ih => simp only [path_succ,mul_pow,mul_div_mul_comm,ih]
  constructor
  · change (∑ x, √(path K n [] x*path L n [] x))≤_; simp_rw [r1]
    simpa using accumulate _ a (fun _ _ => sqrt_nonneg _) aff ap n []
  · have atom x : (P K x-P L x)^2/P L x=(P K x)^2/P L x-2*P K x+P L x := by
      have nz : P L x ≠ 0 := (pos n [] x).ne'
      field_simp [nz]; ring
    simp_rw [atom,sum_add_distrib,sum_sub_distrib,← mul_sum]
    change 1+(_-2*(∑ x,path K n [] x)+∑ x,path L n [] x)≤_
    rw [pathNorm K kn,pathNorm L ln]; ring_nf
    have h := accumulate _ b (fun h x => div_nonneg (sq_nonneg _) (lp h x).le) mom bp n []
    change (∑ x,(path K n [] x)^2/path L n [] x)≤_; simp_rw [r2]; simpa using h

end InformationTheory
