/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

namespace InformationTheory
open Finset

private lemma vand (M U n : ℕ) :
    (∑ x ∈ range (n+1),(M.choose x:ℝ)*(U.choose (n-x):ℝ)) = (M+U).choose n := by
  exact_mod_cast (by rw [Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] :
    (∑ x ∈ range (n+1),M.choose x*U.choose (n-x)) = (M+U).choose n)

/-- **Exact finite-population bias of a corrected recapture size estimate.**
Of $M+U$ distinct objects, $M$ are marked. A uniformly chosen subset of size $n$ contains
$X$ marked objects. The corrected estimate $(M+1)(n+1)/(X+1)-1$ has downward bias
$(n+1)\binom{U}{n+1}/\binom{M+U}{n}$. In particular it is exactly unbiased if and only
if the second sample size is at least the number of unmarked objects. The formula covers
zero marks, an empty sample and a census without singular denominators.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.50, p. 186 (sampling without replacement).
Proved here: the recapture bias formula and the exact unbiasedness condition.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem recapture_size_bias (M U n : ℕ) (valid : n ≤ M + U) :
    let N := M+U
    let w := fun x => (M.choose x:ℝ)*(U.choose (n-x):ℝ)/(N.choose n:ℝ)
    let est := fun x : ℕ => ((M+1:ℕ):ℝ)*(n+1:ℕ)/(x+1:ℕ)-1
    let mean := ∑ x ∈ range (n+1),w x*est x
    (∑ x ∈ range (n+1),w x)=1 ∧ (N:ℝ)-mean=(n+1:ℕ)*(U.choose (n+1):ℝ)/(N.choose n:ℝ) ∧
      mean ≤ N ∧ (mean=N ↔ U≤n) := by
  intro N w est mean
  have den : 0 < (N.choose n:ℝ) := by exact_mod_cast Nat.choose_pos valid
  have mass : (∑ x ∈ range (n+1),w x)=1 := by dsimp only [w]; rw [←sum_div,vand,div_self den.ne']
  have step x : w x*est x = ((n+1:ℕ):ℝ)/(N.choose n:ℝ)*
      ((M+1).choose (x+1):ℝ)*(U.choose (n-x):ℝ)-w x := by
    have h : ((M+1:ℕ):ℝ)*M.choose x = ((M+1).choose (x+1):ℝ)*(x+1:ℕ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq M x
    dsimp only [est,w]; field_simp [den.ne']; push_cast at h ⊢
    linear_combination (n+1)*(U.choose (n-x):ℝ)*h
  have conv := vand (M+1) U (n+1)
  rw [sum_range_succ'] at conv
  simp only [Nat.add_sub_add_right,Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.sub_zero] at conv
  have mult : ((N+1:ℕ):ℝ)*N.choose n = ((N+1).choose (n+1):ℝ)*(n+1:ℕ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq N n
  rw [show M+1+U=N+1 by dsimp [N]; omega] at conv
  have eq : (N:ℝ)-mean=(n+1:ℕ)*(U.choose (n+1):ℝ)/(N.choose n:ℝ) := by
    dsimp only [mean]; simp_rw [step,mul_assoc]; rw [sum_sub_distrib,←mul_sum,mass]
    field_simp [den.ne']; push_cast at mult ⊢; linear_combination mult - (n+1)*conv
  have nn : 0 ≤ ((n+1:ℕ):ℝ)*U.choose (n+1)/(N.choose n:ℝ) := by positivity
  refine ⟨mass,eq,by linarith only [eq,nn],?_⟩
  have zero : (N:ℝ)-mean=0 ↔ U≤n := by
    rw [eq,div_eq_zero_iff,or_iff_left den.ne',mul_eq_zero,or_iff_right (by positivity),
      Nat.cast_eq_zero,
      Nat.choose_eq_zero_iff]; omega
  rw [←zero,sub_eq_zero,eq_comm]

end InformationTheory
