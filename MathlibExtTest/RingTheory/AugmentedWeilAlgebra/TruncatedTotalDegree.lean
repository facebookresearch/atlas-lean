/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.AugmentedWeilAlgebra.TruncatedTotalDegree
meta import Mathlib.Tactic.NormNum

/-!
# Tests for total-degree truncations as augmented Weil algebras

The examples check the order and augmentation of `truncatedTotalDegree`, that its order-change
morphism kills the mixed product `X 0 * X 1` from order `2` to order `1`, the identity and
composition laws of these morphisms, the presentation theorem for the square-zero extension of
the companion API and for an arbitrary augmented Weil algebra in independent universes, and both
directions of the rank-zero isomorphism with `trivialScalar` for a chosen order different from
`0`.
-/

open CategoryTheory AugmentedWeilAlgebra MvPolynomial.TruncatedTotalDegree
open MvPolynomial hiding X

namespace MathlibExtTest.RingTheory.AugmentedWeilAlgebra.TruncatedTotalDegree

universe u v

section Generic

variable {𝕜 : Type v} [Field 𝕜] {σ : Type u} [Finite σ] (k : ℕ)

example : (truncatedTotalDegree.{u} 𝕜 σ k).order = k := truncatedTotalDegree_order 𝕜 σ k

example (i : σ) : (truncatedTotalDegree.{u} 𝕜 σ k).augmentation (X i) = 0 :=
  augmentation_X i

example (x : (truncatedTotalDegree.{u} 𝕜 σ k).carrier) :
    (truncatedTotalDegree.{u} 𝕜 σ k).augmentation x =
      augmentation (σ := σ) (R := 𝕜) (k := k) x :=
  truncatedTotalDegree_augmentation 𝕜 σ k x

example {l : ℕ} (h : k ≤ l) :
    (forgetToCommAlgCat.map (truncatedTotalDegreeTruncate.{u} (𝕜 := 𝕜) (σ := σ) h)).hom =
      truncate h :=
  forgetToCommAlgCat_map_truncatedTotalDegreeTruncate h

example : RingHom.ker (truncatedTotalDegree.{u} 𝕜 σ k).augmentation ^ (k + 1) = ⊥ :=
  (truncatedTotalDegree 𝕜 σ k).augmentationKernel_pow_succ

example : truncatedTotalDegreeTruncate.{u} (𝕜 := 𝕜) (σ := σ) (le_refl k) = 𝟙 _ :=
  truncatedTotalDegreeTruncate_refl k

example {l m : ℕ} (hkl : k ≤ l) (hlm : l ≤ m) :
    truncatedTotalDegreeTruncate.{u} (𝕜 := 𝕜) (σ := σ) hlm ≫ truncatedTotalDegreeTruncate hkl =
      truncatedTotalDegreeTruncate (hkl.trans hlm) :=
  truncatedTotalDegreeTruncate_comp hkl hlm

/-- Every augmented Weil algebra, in independent universes, is a quotient of a total-degree
truncation of its order. -/
example (W : AugmentedWeilAlgebra.{u} 𝕜) :
    ∃ (n : ℕ) (f : truncatedTotalDegree 𝕜 (ULift.{u} (Fin n)) W.order ⟶ W),
      Function.Surjective (forgetToCommAlgCat.map f).hom :=
  exists_surjective_hom_of_truncatedTotalDegree W

end Generic

/-- From order `2` to order `1` the order-change morphism kills `X 0 * X 1`, which is nonzero in
order `2`. -/
example : (forgetToCommAlgCat.map (truncatedTotalDegreeTruncate.{0} (𝕜 := ℚ) (σ := Fin 2)
      (by norm_num : 1 ≤ 2))).hom (X 0 * X 1) = 0 ∧
    (X 0 * X 1 : TruncatedTotalDegree (Fin 2) ℚ 2) ≠ 0 := by
  refine ⟨?_, X_mul_X_ne_zero le_rfl 0 1⟩
  change truncate (σ := Fin 2) (R := ℚ) (by norm_num : 1 ≤ 2) (X 0 * X 1) = 0
  rw [map_mul, truncate_X, truncate_X, X_mul_X_eq_zero]

/-- The square-zero extension `ℚ ⊕ ℚ ^ 2`, of order `1`, is a quotient of a total-degree
truncation of order `1`. -/
example : ∃ (n : ℕ) (f : truncatedTotalDegree ℚ (ULift.{0} (Fin n))
      (finiteSquareZero.{0} ℚ 2).order ⟶ finiteSquareZero ℚ 2),
    Function.Surjective (forgetToCommAlgCat.map f).hom :=
  exists_surjective_hom_of_truncatedTotalDegree _

/-! ### The rank-zero isomorphism, with chosen order `5` -/

example (x : (truncatedTotalDegree.{0} ℚ Empty 5).carrier) :
    ((forgetToCommAlgCat.map (truncatedTotalDegreeIsoTrivialScalar ℚ Empty 5).hom).hom x).down =
      augmentation (σ := Empty) (R := ℚ) (k := 5) x := by
  rw [truncatedTotalDegreeIsoTrivialScalar_hom_apply]

example (c : (trivialScalar.{0} ℚ).carrier) :
    (forgetToCommAlgCat.map (truncatedTotalDegreeIsoTrivialScalar ℚ Empty 5).inv).hom c =
      algebraMap ℚ (TruncatedTotalDegree Empty ℚ 5) c.down :=
  truncatedTotalDegreeIsoTrivialScalar_inv_apply ℚ Empty 5 c

/-- The composite of the two directions is the identity on the truncation. -/
example (x : (truncatedTotalDegree.{0} ℚ Empty 5).carrier) :
    (forgetToCommAlgCat.map (truncatedTotalDegreeIsoTrivialScalar ℚ Empty 5).inv).hom
      ((forgetToCommAlgCat.map (truncatedTotalDegreeIsoTrivialScalar ℚ Empty 5).hom).hom x) =
        x := by
  change algebraMap ℚ (TruncatedTotalDegree Empty ℚ 5)
    (augmentation (σ := Empty) (R := ℚ) (k := 5) x) = x
  obtain ⟨p, rfl⟩ := mk_surjective (k := 5) x
  rw [augmentation_mk, ← AlgHom.commutes (mk 5), MvPolynomial.algebraMap_eq]
  exact congrArg (mk 5) (MvPolynomial.eq_C_of_isEmpty p).symm

/-- The other composite sends `ULift.up 3` to `ULift.up 3`. -/
example : (forgetToCommAlgCat.map (truncatedTotalDegreeIsoTrivialScalar ℚ Empty 5).hom).hom
    ((forgetToCommAlgCat.map (truncatedTotalDegreeIsoTrivialScalar ℚ Empty 5).inv).hom
      (ULift.up 3)) = ULift.up 3 := by
  change ULift.up (augmentation (σ := Empty) (R := ℚ) (k := 5)
    (algebraMap ℚ (TruncatedTotalDegree Empty ℚ 5) 3)) = ULift.up 3
  rw [AlgHom.commutes]
  rfl

end MathlibExtTest.RingTheory.AugmentedWeilAlgebra.TruncatedTotalDegree
