/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Polynomial Finset
open scoped BigOperators

/-- **Low count probabilities identify odds on distinct integer jump lengths.**
A success at coordinate $i$ contributes $i+1$ to a count, with at most one independent
trial per length. With odds $a_i\ge0$ (zero allows absence), divide the generating
polynomial by its value at zero to remove the unknown zero-atom probability. For two
panels of the same maximum length $n$, the resulting coefficients through degree $k$
agree exactly when the first $k$ odds agree, even when sums of smaller jumps collide.
The degree-$j+1$ coefficient minus the contribution of all shorter jumps is $a_j$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, specifies independent binary coordinates with
individual biases. The triangular inverse for weighted counts with distinct positive integer
jump lengths is proved here. -/
theorem distinct_jump_prefix_inverse (n k : ℕ) (kn : k ≤ n) (a b : ℕ → ℝ) (s t : ℝ)
    (ps : 0 < s) (pt : 0 < t) :
    let G := fun (v : ℕ → ℝ) m => ∏ i∈range m,(1+C (v i)*X^(i+1) : ℝ[X])
    let Q := fun (v : ℕ → ℝ) (z : ℝ) => C z*G v n
    let r := fun (P : ℝ[X]) j => P.coeff j/P.coeff 0
    (∀ j<n,r (Q a s) (j+1)-(G a j).coeff (j+1)=a j) ∧
      ((∀ j≤k,r (Q a s) j=r (Q b t) j) ↔ ∀ i<k,a i=b i) := by
  intro G Q r
  have step (v : ℕ → ℝ) m j : (G v (m+1)).coeff j=(G v m).coeff j+
      if m+1≤j then v m*(G v m).coeff (j-(m+1)) else 0 := by
    dsimp only [G]; rw [prod_range_succ,mul_add,mul_one,coeff_add,←mul_assoc,coeff_mul_X_pow']
    split_ifs <;> simp only [coeff_mul_C]; ring
  have low (v : ℕ → ℝ) m j (le : j≤m) : (G v m).coeff j=(G v j).coeff j := by
    induction m,le using Nat.le_induction with
    | base => rfl
    | succ m jm ih => rw [step,ite_eq_right (by omega),add_zero,ih]
  have zero v m : (G v m).coeff 0=1 := by rw [low _ _ _ (Nat.zero_le _)]; simp [G]
  have ratio v z (pz : 0<z) j : r (Q v z) j=(G v n).coeff j := by
    dsimp only [r,Q]; simp only [coeff_C_mul,zero,mul_one]; field_simp [pz.ne']
  have next v j (jn : j<n) : (G v n).coeff (j+1)=(G v j).coeff (j+1)+v j := by
    rw [low _ _ _ jn,step,ite_eq_left le_rfl,Nat.sub_self,zero,mul_one]
  have same m (h : ∀ i<m,a i=b i) : G a m=G b m :=
    prod_congr rfl (fun i hi => by rw [h i (mem_range.mp hi)])
  refine ⟨fun j hj => by rw [ratio _ _ ps,next _ _ hj]; ring,⟨?_,?_⟩⟩
  · intro vals
    have seq m (mk : m≤k) : ∀ i<m,a i=b i := by
      induction m with
      | zero => simp
      | succ m ih =>
        have prev := ih (by omega); have h := vals (m+1) mk
        rw [ratio _ _ ps,ratio _ _ pt,next _ _ (by omega),next _ _ (by omega),same m prev] at h
        intro i hi; rcases Nat.lt_or_eq_of_le (by omega : i≤m) with lt|rfl
        · exact prev i lt
        · linarith only [h]
    exact seq k le_rfl
  · intro vals j hj; rw [ratio _ _ ps,ratio _ _ pt,low _ _ _ (hj.trans kn),low _ _ _ (hj.trans kn)]
    rw [same j (fun i hi => vals i (hi.trans_le hj))]

end MathlibExt.Probability
