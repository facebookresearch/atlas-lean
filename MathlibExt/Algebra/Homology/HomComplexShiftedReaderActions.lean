/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplexComparisonHomotopy
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift

/-!
# Original cochain-map actions under the native shifted Hom reader

The existing native `CohomologyClass.homAddEquiv` reads a degree `n` class
as an actual morphism from `[K]` to `[L[n]]` in the homotopy category.
The actual class actions retain the original source map and shifted target map.
The comparison reader therefore has the same original two-endpoint formula
under this canonical native reader.

No Hom equivalence, shift isomorphism or homotopy bifunctor is reconstructed.
Only the characteristic equations of the existing native reader are proved.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace CochainComplex.HomComplex.CohomologyClass

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {K L M K' L' : CochainComplex C ℤ}

/-- **The canonical native shifted reader retains the original source action.**

**Hypotheses.** Let `C` be preadditive with independent worlds. Take an
actual cochain map `f : K ⟶ L` and a native degree `n` class `x : L → M`.
The existing native shifted Hom reader sends the actual precomposed class
to its original homotopy-category source map followed by the original reader.
The target is `[M[n]]`, with the native cochain shift left unchanged.

Source: derived here. -/
theorem homAddEquiv_precomp (f : K ⟶ L) {n : ℤ} (x : CohomologyClass L M n) :
    homAddEquiv (K := K) (L := M) (n := n) (precomp f n x) =
      (HomotopyCategory.quotient C (.up ℤ)).map f ≫
        homAddEquiv (K := L) (L := M) (n := n) x := by
  change toHom (precomp f n x) = (HomotopyCategory.quotient C (.up ℤ)).map f ≫ toHom x
  refine CohomologyClass.rec ?_ x
  intro z
  rw [precomp_mk, toHom_mk, toHom_mk, Cocycle.equivHomShift_symm_precomp, Functor.map_comp]

/-- **The canonical native shifted reader retains the original target action.**

**Hypotheses.** Let `C` be preadditive with independent worlds. Take an
actual cochain map `g : L ⟶ M` and a native degree `n` class `x : K → L`.
The existing native shifted Hom reader sends the actual postcomposed class
to the original reader followed by the homotopy quotient of `g[n]`.
The original shift and cochain map are retained.

Source: derived here. -/
theorem homAddEquiv_postcomp (g : L ⟶ M) {n : ℤ} (x : CohomologyClass K L n) :
    homAddEquiv (K := K) (L := M) (n := n) (postcomp g n x) =
      homAddEquiv (K := K) (L := L) (n := n) x ≫
        (HomotopyCategory.quotient C (.up ℤ)).map (g⟦n⟧') := by
  change toHom (postcomp g n x) = toHom x ≫
    (HomotopyCategory.quotient C (.up ℤ)).map (g⟦n⟧')
  refine CohomologyClass.rec ?_ x
  intro z
  rw [postcomp_mk, toHom_mk, toHom_mk, Cocycle.equivHomShift_symm_postcomp, Functor.map_comp]

/-- **The existing native shifted reader has the original comparison-map formula.**

**Hypotheses.** Let `C` be preadditive with independent worlds, take actual
cochain isomorphisms `a : K ≅ K'`, `b : L ≅ L'` and a native degree `n`
class `x : K → L`. Reading the already constructed comparison reader gives
the quotient of `a.inv`, the original native reader of `x`, and the quotient
of `b.hom[n]`, in that order. All comparison maps are the actual original maps.

Source: derived here. -/
theorem homAddEquiv_transport (a : K ≅ K') (b : L ≅ L') {n : ℤ}
    (x : CohomologyClass K L n) :
    homAddEquiv (K := K') (L := L') (n := n) (transport a b n x) =
      (HomotopyCategory.quotient C (.up ℤ)).map a.inv ≫
        homAddEquiv (K := K) (L := L) (n := n) x ≫
          (HomotopyCategory.quotient C (.up ℤ)).map (b.hom⟦n⟧') := by
  rw [transport_eq_actions, homAddEquiv_postcomp, homAddEquiv_precomp]
  exact Category.assoc _ _ _

end CochainComplex.HomComplex.CohomologyClass
