/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

private lemma cancel_fiber {A : Type*} [Fintype A] [Nonempty A] {n : ℕ} (p : A → ℝ)
    (g : (Fin n → A) → ℝ) (i : Fin n) (zero : ∀ x, (∑ a, p a * g (Function.update x i a)) = 0) :
    (∑ x : Fin n → A, (∏ j, p (x j)) * g x) = 0 := by
  classical
  let e := Equiv.funSplitAt i A; let d := Classical.arbitrary A
  let x (z : {j : Fin n // j ≠ i} → A) := e.symm (d,z)
  have upd z a : e.symm (a,z)=Function.update (x z) i a := by
    apply e.injective; rw [Equiv.apply_symm_apply]; ext
    · simp [e,Equiv.funSplitAt,Equiv.piSplitAt]
    · rename_i j; simp [e,x,Equiv.funSplitAt,Equiv.piSplitAt,j.property]
  let w z := ∏ j ∈ univ.erase i,p (x z j)
  have prod z a : (∏ j,p (Function.update (x z) i a j))=w z*p a := by
    rw [← prod_erase_mul _ _ (mem_univ i),Function.update_self]; congr 1
    apply prod_congr rfl; intro j hj; rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [← e.symm.sum_comp (fun y => (∏ j,p (y j))*g y),Fintype.sum_prod_type,sum_comm]
  apply sum_eq_zero; intro z _; simp_rw [upd,prod,mul_assoc, ← mul_sum,zero,mul_zero]

open Classical in
/-- **Product Fourier terms with one exact support form one orthogonal component.**
Expand a real score on independent draws from a full-support finite alphabet, using a
product Fourier basis with distinguished constant factor. Decompose the score into pieces
indexed by coordinate sets: each piece ignores outside coordinates and averages to zero
in each of its own coordinates. At every input the piece for $S$ is the sum of the terms
whose nonconstant factors occur at exactly $S$, not at a proper subset of $S$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 8.36, equation (8.4), p. 219. The source characterizes
the pieces by condition (2) of Theorem 8.35. The pointwise mean-zero condition assumed here
holds for those pieces by Exercise 8.16, p. 236, with $T = [n] \setminus \{i\}$ for $i \in S$
(not read; unverified). The vanishing of a piece's other Fourier coefficients follows from
Corollaries 8.20 and 8.21, p. 213 (not read; unverified). -/
theorem exact_support_components {A B : Type*} [Fintype A] [Nonempty A] [Fintype B] [DecidableEq B]
    (n : ℕ) (p : A → Set.Ioc (0 : ℝ) 1) (o : B) (φ : B → A → ℝ) (unit : ∀ a, φ o a = 1)
    (center : ∀ j, j ≠ o → (∑ a, (p a : ℝ) * φ j a) = 0)
    (F : Module.Basis (Fin n → B) ℝ ((Fin n → A) → ℝ))
    (tensor : ∀ v x, F v x = ∏ i, φ (v i) (x i))
    (coef : ∀ g v, F.repr g v = ∑ x : Fin n → A, (∏ i, (p (x i) : ℝ)) * (g x * F v x))
    (f : (Fin n → A) → ℝ) (u : Finset (Fin n) → (Fin n → A) → ℝ)
    (split : ∀ x, f x = ∑ S, u S x)
    (outside : ∀ S i, i ∉ S → ∀ x a, u S (Function.update x i a) = u S x)
    (inside : ∀ S i, i ∈ S → ∀ x, (∑ a, (p a : ℝ) * u S (Function.update x i a)) = 0)
    (S : Finset (Fin n)) (x : Fin n → A) :
    u S x = ∑ v with (univ.filter fun i => v i ≠ o) = S, F.repr f v * F v x := by
  classical
  let T (v : Fin n → B) := univ.filter fun j => v j≠o
  have vanish U v (ne : T v≠U) : F.repr (u U) v=0 := by
    rw [coef]; obtain ⟨i,h⟩ : ∃ i,¬(i∈T v ↔ i∈U) := by
      by_contra! H; exact ne (Finset.ext H)
    apply cancel_fiber (p := fun a => (p a:ℝ)) (i := i); intro y
    let P := ∏ j ∈ univ.erase i,φ (v j) (y j)
    have factor a : F v (Function.update y i a)=P*φ (v i) a := by
      rw [tensor, ← prod_erase_mul _ _ (mem_univ i),Function.update_self]; congr 1
      apply prod_congr rfl; intro j hj; rw [Function.update_of_ne (ne_of_mem_erase hj)]
    simp_rw [factor]; by_cases mem : i∈U
    · have z : v i=o := by by_contra nz; exact h (iff_of_true (mem_filter.mpr ⟨mem_univ _,nz⟩) mem)
      simp only [z,unit,mul_one, ← mul_assoc, ← sum_mul,inside U i mem,zero_mul]
    · have nz : v i≠o := by intro z; apply h; simp [T,z,mem]
      simp_rw [outside U i mem]; have rearr a : (p a:ℝ)*(u U y*(P*φ (v i) a))=
          (u U y*P)*((p a:ℝ)*φ (v i) a) := by ring
      simp_rw [rearr, ← mul_sum,center _ nz,mul_zero]
  have keep v : F.repr f v=F.repr (u (T v)) v := by
    have ef : f=∑ U,u U := by funext y; simpa only [Finset.sum_apply] using split y
    rw [ef,map_sum,Finsupp.finsetSum_apply]; apply sum_eq_single (T v)
    · intro U _ ne; exact vanish U v (Ne.symm ne)
    · simp
  rw [sum_filter]; calc u S x = ∑ v,F.repr (u S) v*F v x := by
                         simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using
                           (congrFun (F.sum_repr (u S)) x).symm
                      _ = _ := by
                         apply sum_congr rfl; intro v _; change _=if T v=S then _ else _
                         by_cases eq : T v=S
                         · rw [ite_eq_left eq,keep v,eq]
                         · rw [ite_eq_right eq,vanish S v eq,zero_mul]

end MathlibExt.Complexity
