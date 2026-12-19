/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **The sparse fourth-moment bound is sharp exactly at support-product equality.**
Let $n\ge 0$ and let $f$ be a nonzero real function on the Boolean cube $\{-1,1\}^n$, which has
$2^n$ points. Let $u$ be the number of points $x$ with $f(x)\ne0$, and $s$ the number of sets $S$
of coordinates whose Walsh coefficient $\hat f(S)$, the uniform average of $f\chi_S$ over the
cube, is nonzero. Let $E$ and $Q$ be the uniform averages of $f^2$ and $f^4$ over the cube. Then
$Q\le sE^2$. Moreover $Q=sE^2$ holds if and only if $us=2^n$, and also if and only if
$f(x)^2=sE$ at every point $x$ with $f(x)\ne0$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 9.34, p. 276, for the bound $Q\le sE^2$. Exercise 3.15,
pp. 86–87, is a separate problem on the uncertainty principle and its equality cases. Both
equivalences above are derived here, not taken from either exercise. -/
theorem sparse_walsh_extremal_support {n : ℕ} (f : BoolCube n → ℝ) (hf : f ≠ 0) :
    let c := boolFourierCoeff n f
    let A := (univ : Finset (BoolCube n)).filter fun x => f x ≠ 0
    let B := (univ : Finset (Finset (Fin n))).filter fun S => c S ≠ 0
    let E := 𝔼 x, f x^2; let Q := 𝔼 x, f x^4
    Q ≤ B.card*E^2 ∧ (Q=B.card*E^2 ↔ A.card*B.card=2^n) ∧
      (Q=B.card*E^2 ↔ ∀ x ∈ A, f x^2=B.card*E) := by
  classical
  intro c A B E Q
  let N := (2:ℝ)^n
  let s := (B.card:ℝ)
  have np : 0<N := by dsimp [N]; positivity
  have moments (k : ℕ) (pos : 0<k) : (∑ x∈A,f x^k)=∑ x,f x^k := by
    apply sum_subset (subset_univ _); intro x _ h
    have z : f x=0 := by simpa [A] using h
    simp [z,zero_pow pos.ne']
  have m2 : (∑ x∈A,f x^2)=E*N  := by
    rw [moments _ (by decide)]
    dsimp only [E]; rw [expect_eq_sum_div_two_pow,div_mul_cancel₀ _ np.ne']
  have m4 : (∑ x∈A,(f x^2)^2)=Q*N  := by
    simp_rw [← pow_mul]; simpa [Q,expect_eq_sum_div_two_pow,N,np.ne'] using moments 4 (by decide)
  have a_pos : A.Nonempty  := by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hf; exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  have ep : 0<E := by
    have h := sum_pos (s := A) (fun x hx => sq_pos_of_ne_zero (mem_filter.mp hx).2) a_pos
    rw [m2] at h; exact pos_of_mul_pos_left h np.le
  have bound x : f x^2 ≤ s*E := by
    have inv : ∑ S∈B,c S*cubeChi n S x = f x := by
      rw [←sum_boolFourierCoeff_mul_cubeChi f x]; apply sum_subset (subset_univ _)
      intro S _ notin
      have zero : c S=0 := by simpa [B] using notin
      rw [zero,zero_mul]
    have en : (∑ S∈B,(c S*cubeChi n S x)^2)=E := by
      simp_rw [mul_pow, sq (cubeChi ..),cubeChi_mul_self,mul_one]
      rw [show E = ∑ S,c S^2 from expect_sq_eq_sum_boolFourierCoeff_sq f]
      apply sum_subset (subset_univ _); intro S _ notin
      have zero : c S=0 := by simpa [B] using notin
      simp [zero]
    have h := sq_sum_le_card_mul_sum_sq (s := B) (f := fun S => c S*cubeChi n S x)
    rwa [inv,en] at h
  let d x := f x^2 * (s*E-f x^2)
  have nn x : 0 ≤ d x := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (bound x))
  have gap : (s*E^2-Q)*N = ∑ x ∈ A,d x := by
    have t x : d x = f x^2*(s*E)-(f x^2)^2 := by dsimp [d]; ring
    simp_rw [t,sum_sub_distrib,←sum_mul,m2,m4]; ring
  have upper : Q≤s*E^2 := sub_nonneg.mp ((mul_nonneg_iff_of_pos_right np).mp
    (gap ▸ sum_nonneg fun x _ => nn x))
  have flat : Q=s*E^2 ↔ ∀ x ∈ A, f x^2=s*E := by
    rw [eq_comm,←sub_eq_zero,←mul_eq_zero_iff_right np.ne',gap,
      sum_eq_zero_iff_of_nonneg fun x _ => nn x]
    apply forall_congr'; intro x; apply forall_congr'; intro hx
    simp only [d,mul_eq_zero,pow_ne_zero 2 (mem_filter.mp hx).2,false_or,sub_eq_zero]
    exact eq_comm
  refine ⟨upper,?_,flat⟩; constructor
  · intro eq; have h := m2; rw [sum_congr rfl (flat.mp eq),sum_const,nsmul_eq_mul] at h
    have prod : (A.card:ℝ)*s=N := by nlinarith only [h,ep]
    dsimp [s,N] at prod; exact_mod_cast prod
  · intro count; have count' : (A.card:ℝ)*s=N := by dsimp [s,N]; exact_mod_cast count
    have cs := sq_sum_le_card_mul_sum_sq (s := A) (f := fun x => f x^2)
    rw [m2,m4] at cs
    have h := mul_le_mul_of_nonneg_right cs (show 0 ≤ s by dsimp [s]; positivity)
    have eq : (A.card:ℝ)*(Q*N)*s=N*(Q*N) := by rw [←count']; ring
    rw [eq] at h; apply le_antisymm upper
    nlinarith only [h,sq_pos_of_pos np]

end BooleanCube
