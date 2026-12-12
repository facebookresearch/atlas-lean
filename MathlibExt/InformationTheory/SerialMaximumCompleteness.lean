/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Unbiased inference for an unknown serial-number endpoint from a sample maximum.**
From the labels $1,\ldots,N$ draw $s=k+1$ distinct labels uniformly. For every real target
$T(N)$ there is exactly one unbiased function of the maximum on its possible support.
At maximum $j+1$ it is the difference of consecutive values of $\binom Ns T(N)$ divided
by $\binom jk$. In particular the unbiased endpoint estimate is $(s+1)(j+1)/s-1$.
The identity holds down to a census and imposes no constraints on impossible maxima.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.50, p. 186 (sampling without replacement).
Proved here: the maximum-based inversion for arbitrary endpoint targets.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem serial_maximum_completeness (k : ℕ) (T : ℕ → ℝ) :
    let C := fun N : ℕ => (N.choose (k+1):ℝ)
    let E := fun N (f : ℕ → ℝ) => (∑ j ∈ range N,(j.choose k:ℝ)*f (j+1))/C N
    let U := fun j : ℕ => (C (j+1)*T (j+1)-C j*T j)/(j.choose k:ℝ)
    (∀ f : ℕ → ℝ,(∀ N,k<N → E N f=T N) ↔ ∀ j,k≤j → f (j+1)=U j) ∧
      (∀ j,k≤j → ((C (j+1)*(j+1:ℕ)-C j*j)/(j.choose k:ℝ))=
        ((k+2:ℕ):ℝ)*(j+1:ℕ)/(k+1:ℕ)-1) := by
  intro C E U
  have pos N (h : k<N) : 0<C N := by dsimp only [C]; exact_mod_cast Nat.choose_pos h
  have ck : C k=0 := by simp [C]
  constructor
  · intro f; constructor
    · intro h j kj
      have mass (N : ℕ) (hN : k≤N) : (∑ i ∈ range N,(i.choose k:ℝ)*f (i+1))=C N*T N := by
        rcases hN.eq_or_lt with rfl|lt
        · rw [ck,zero_mul]
          exact sum_eq_zero fun i hi => by simp [Nat.choose_eq_zero_of_lt (mem_range.mp hi)]
        · have e := (div_eq_iff (pos N lt).ne').mp (h N lt); rw [mul_comm]; exact e
      have a := mass j kj; have b := mass (j+1) (by omega); rw [sum_range_succ,a] at b
      apply (eq_div_iff (by exact_mod_cast (Nat.choose_pos kj).ne')).mpr; linarith only [b]
    · intro h N hN
      have partialSum (l : ℕ) : (∑ j ∈ range l,(j.choose k:ℝ)*f (j+1))=C l*T l := by
        induction l with
        | zero => simp [C]
        | succ j ih =>
          rw [sum_range_succ,ih]; by_cases kj : k≤j
          · have d := (eq_div_iff (by exact_mod_cast (Nat.choose_pos kj).ne')).mp (h j kj)
            linarith only [d]
          · have low := Nat.lt_of_not_ge kj
            simp [C,Nat.choose_eq_zero_of_lt low,Nat.choose_eq_zero_of_lt (by omega : j<k+1),
              Nat.choose_eq_zero_of_lt (by omega : j+1<k+1)]
      dsimp only [E]; rw [partialSum]; field_simp [(pos N hN).ne']
  · intro j kj
    have pas : C (j+1)=C j+(j.choose k:ℝ) := by
      dsimp [C]; rw [Nat.choose_succ_succ']; push_cast; ring
    have mult : C (j+1)*(k+1:ℕ)=((j+1:ℕ):ℝ)*j.choose k := by
      dsimp only [C]; exact_mod_cast (Nat.add_one_mul_choose_eq j k).symm
    have nz : (j.choose k:ℝ)≠0 := by exact_mod_cast (Nat.choose_pos kj).ne'
    field_simp [nz]; push_cast at mult ⊢; linear_combination mult+(k+1)*j*pas

end InformationTheory
