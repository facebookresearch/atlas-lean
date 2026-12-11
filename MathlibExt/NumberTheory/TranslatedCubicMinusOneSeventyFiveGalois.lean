/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.CubicDiscriminant
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A translated rational cubic with symmetric Galois group

## References
* R. B. Ash, [*Abstract Algebra: The Basic Graduate Year*, Chapter 6](https://web.archive.org/web/20210519211936id_/https://faculty.math.illinois.edu/~r-ash/Algebra/Chapter6.pdf),
  §6.6, problem 4, p. 19 and [worked solution](https://web.archive.org/web/20210519211914id_/https://faculty.math.illinois.edu/~r-ash/Algebra/SolutionsChap6-10.pdf), p. 5.
-/

namespace MetaMathlibExt
open Polynomial Ideal
noncomputable section
private abbrev f : ℚ[X] := X^3+3*X^2-2*X+1
private abbrev g (R : Type*) [CommRing R] : R[X] := X^3-C 5*X+C 5
private lemma translate : f.comp (X-1) = g ℚ := by simp [f,g,map_ofNat]; ring
private lemma irr : Irreducible (g ℚ) := by
  have M : (g ℤ).Monic := by unfold g; monicity!
  have D : (g ℤ).degree = 3 := by unfold g; compute_degree!
  have e : (g ℤ).map (Int.castRingHom ℚ) = g ℚ := by simp [g,map_ofNat]
  rw [←e, ← IsPrimitive.Int.irreducible_iff_irreducible_map_cast M.isPrimitive]
  apply irreducible_of_eisenstein_criterion (P := span {(5 : ℤ)}) _ _ _ _ _ M.isPrimitive
  · rw [span_singleton_prime (by decide)]; exact Int.prime_iff_natAbs_prime.mpr (by decide)
  · rw [M.leadingCoeff,mem_span_singleton]; decide
  · intro n hn; rw [D] at hn; norm_cast at hn; rw [mem_span_singleton]
    interval_cases n <;> norm_num [g,coeff_X_pow,coeff_C_mul,coeff_C,coeff_X]
  · rw [D]; decide
  · rw [span_singleton_pow,mem_span_singleton]; norm_num [g]
private lemma unique_root {x y : ℝ} (X : x ^ 3 - 5 * x + 5 = 0)
    (Y : y ^ 3 - 5 * y + 5 = 0) : x = y := by
  by_contra h
  have p : x^2+x*y+y^2 = 5 := by
    apply sub_eq_zero.mp; apply (mul_eq_zero.mp (show (x-y)*(x^2+x*y+y^2-5)=0 by
      linear_combination X-Y)).resolve_left (sub_ne_zero.mpr h)
  have q : x*y*(x+y)=5 := by linear_combination x*p-X
  have d : ((x-y)*(2*x+y)*(x+2*y))^2 = 4*(x^2+x*y+y^2)^3-27*(x*y*(x+y))^2 := by ring
  rw [p,q] at d; nlinarith [sq_nonneg ((x-y)*(2*x+y)*(x+2*y))]

/-- **The cubic $X^3+3X^2-2X+1$ is irreducible with Galois group $S_3$.**
Over the rationals, substituting $X-1$ gives the depressed cubic $X^3-5X+5$. Both
polynomial discriminants equal $-175$. The Galois action on the three complex roots of
the original cubic gives every permutation.

Source: R. B. Ash, [*Abstract Algebra: The Basic Graduate Year*, Chapter 6](https://web.archive.org/web/20210519211936id_/https://faculty.math.illinois.edu/~r-ash/Algebra/Chapter6.pdf),
§6.6, problem 4, p. 19 and [worked solution](https://web.archive.org/web/20210519211914id_/https://faculty.math.illinois.edu/~r-ash/Algebra/SolutionsChap6-10.pdf), p. 5. -/
public theorem translated_cubic_minus_one_seventy_five_galois :
    let F : ℚ[X] := X ^ 3 + 3 * X ^ 2 - 2 * X + 1
    letI : Fact (F.map (algebraMap ℚ ℂ)).Splits := ⟨IsAlgClosed.splits _⟩
    F.comp (X - 1) = X ^ 3 - C 5 * X + C 5 ∧ (⟨1,3,-2,1⟩ : Cubic ℚ).discr = -175 ∧
      (⟨1,0,-5,5⟩ : Cubic ℚ).discr = -175 ∧ Irreducible F ∧ Fintype.card (F.rootSet ℂ) = 3 ∧
      Function.Bijective (Gal.galActionHom F ℂ) := by
  let : Fact (f.map (algebraMap ℚ ℂ)).Splits := ⟨IsAlgClosed.splits _⟩
  have e : algEquivAevalXAddC (R := ℚ) (-1) f = g ℚ := by
    rw [algEquivAevalXAddC_apply]; simp [f,g,map_ofNat]; ring
  have hi : Irreducible f := (MulEquiv.irreducible_iff (algEquivAevalXAddC (-1 : ℚ))).mp
    (by rw [e]; exact irr)
  have nd : f.natDegree = 3 := by unfold f; compute_degree!
  have cc := card_rootSet_eq_natDegree (K := ℂ) hi.separable (IsAlgClosed.splits _); rw [nd] at cc
  have real_le : Fintype.card (f.rootSet ℝ) ≤ 1 := by
    apply Fintype.card_le_one_iff_subsingleton.mpr; constructor; intro x y
    have root (z : f.rootSet ℝ) : (z.val+1)^3-5*(z.val+1)+5=0 := by
      have h := (mem_rootSet_of_ne hi.ne_zero).mp z.property
      simp [f,map_ofNat] at h; linear_combination h
    apply Subtype.ext; linarith [unique_root (root x) (root y)]
  refine ⟨translate, by norm_num [Cubic.discr], by norm_num [Cubic.discr],hi,cc,?_⟩
  change Function.Bijective (Gal.galActionHom f ℂ)
  exact Gal.galActionHom_bijective_of_prime_degree' (p := f) hi (by rw [nd]; decide)
    (by omega) (by omega)

end
end MetaMathlibExt
