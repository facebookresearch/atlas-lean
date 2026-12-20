/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **Superset congruences characterize integrality of the inverse binary Walsh transform.**
For $X,T,U$ ranging over subsets of the $n$ coordinates and integer numerators $a_T$, Walsh
inversion at the vertex with negative coordinates $X$ has numerator
$H(X)=\sum_T a_T(-1)^{|X\cap T|}$ and denominator $2^n$. Put
$b(U)=(-2)^{|U|}\sum_{T\supseteq U}a_T$. Then $H(X)=\sum_{U\subseteq X}b(U)$ for every $X$,
and all the quotients $H(X)/2^n$ are integers exactly when $2^n$ divides $b(U)$ for every $U$.
No degree or sign restriction is imposed on the inverse table.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.11(b), p. 36, asks for degree-dependent granularity of the
Walsh coefficients of a sign function. The exact simultaneous superset congruences testing
whether proposed integer Walsh numerators invert to an integer-valued cube table, without a
Boolean range or a degree bound, are proved here. -/
theorem integral_walsh_spectrum_lattice {n : ℕ} (a : Finset (Fin n) → ℤ) :
    let H := fun X : Finset (Fin n) => ∑ T : Finset (Fin n),a T*(-1)^(X∩T).card
    let b := fun U : Finset (Fin n) => (-2:ℤ)^U.card * ∑ T with U⊆T,a T
    let N := (2:ℤ)^n
    (∀ X,H X=∑ U∈X.powerset,b U) ∧
      ((∀ X,N ∣ H X) ↔ ∀ U,N ∣ b U) := by
  classical
  intro H b N
  have kernel (X T : Finset (Fin n)) : (-1:ℤ)^(X∩T).card=
      ∑ U∈X.powerset,if U⊆T then (-2:ℤ)^U.card else 0 := by
    have z := prod_one_add (f := fun _ : Fin n => (-2:ℤ)) (X∩T)
    norm_num at z; rw [←sum_filter]; convert z using 1; congr 1; ext U; simp [subset_inter_iff]
  have expand X : H X=∑ U∈X.powerset,b U := by
    dsimp only [H]; simp_rw [kernel,mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro U _
    dsimp only [b]; rw [mul_sum,sum_filter]; apply sum_congr rfl; intro T _; split_ifs <;> ring
  refine ⟨expand,⟨?_,fun h X => expand X ▸ dvd_sum (fun U _ => h U)⟩⟩
  intro h U; apply Finset.strongInductionOn (p := fun V => N ∣ b V) U
  intro U ih
  have s : N ∣ ∑ V∈U.powerset.erase U,b V := dvd_sum (fun V hv => by
      have e := mem_erase.mp hv; exact ih V (ssubset_of_subset_of_ne (mem_powerset.mp e.2) e.1))
  have d := h U; rw [expand,←sum_erase_add _ _ (mem_powerset_self U)] at d
  exact (dvd_add_right s).mp d

end BooleanCube
