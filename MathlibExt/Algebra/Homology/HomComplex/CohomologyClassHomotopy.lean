/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CohomologyClassMap

/-!
# Homotopy invariance of homogeneous cohomology-class maps

The native equivalence between homogeneous cohomology classes and morphisms in
the homotopy category respects both variances. Consequently homotopic complex
maps act identically on cohomology classes.

The covariant formula uses the actual shifted target map. Its homotopy is the
native shifted homotopy, including its degree sign. These statements apply to
unbounded complexes in any preadditive category.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v

namespace CochainComplex.HomComplex.CohomologyClass

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {K K' L L' : CochainComplex C ℤ} {n : ℤ}

/-- The native homotopy-category reader respects precomposition. -/
theorem toHom_precomp (f : K' ⟶ K) (x : CohomologyClass K L n) :
    toHom (precomp f x) =
      (HomotopyCategory.quotient C (.up ℤ)).map f ≫ toHom x := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  rw [precomp_mk, toHom_mk, toHom_mk,
    Cocycle.equivHomShift_symm_precomp, Functor.map_comp]

/-- The native homotopy-category reader respects the actual shifted target map. -/
theorem toHom_postcomp (g : L ⟶ L') (x : CohomologyClass K L n) :
    toHom (postcomp g x) =
      toHom x ≫ (HomotopyCategory.quotient C (.up ℤ)).map (g⟦n⟧') := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  rw [postcomp_mk, toHom_mk, toHom_mk,
    Cocycle.equivHomShift_symm_postcomp, Functor.map_comp]

/-- Homotopic source maps induce the same contravariant class map. -/
theorem precomp_eq_of_homotopy {f g : K' ⟶ K} (h : Homotopy f g)
    (x : CohomologyClass K L n) : precomp f x = precomp g x := by
  apply (toHom_bijective K' L n).1
  rw [toHom_precomp, toHom_precomp, HomotopyCategory.eq_of_homotopy f g h]

/-- Homotopic target maps induce the same covariant class map. -/
theorem postcomp_eq_of_homotopy {f g : L ⟶ L'} (h : Homotopy f g)
    (x : CohomologyClass K L n) : postcomp f x = postcomp g x := by
  apply (toHom_bijective K L' n).1
  rw [toHom_postcomp, toHom_postcomp,
    HomotopyCategory.eq_of_homotopy (f⟦n⟧') (g⟦n⟧') (h.shift n)]

/-- Simultaneous source and target homotopies give the same two-variable action. -/
theorem precomp_postcomp_eq_of_homotopies {f f' : K' ⟶ K} {g g' : L ⟶ L'}
    (hf : Homotopy f f') (hg : Homotopy g g') (x : CohomologyClass K L n) :
    postcomp g (precomp f x) = postcomp g' (precomp f' x) := by
  rw [precomp_eq_of_homotopy hf, postcomp_eq_of_homotopy hg]

end CochainComplex.HomComplex.CohomologyClass
