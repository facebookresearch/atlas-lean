/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Tactic

/-!
# Original homology of a single-degree truncation interval

The original maps in the standard truncation triangles induce isomorphisms on the
appropriate homology degree. They give the natural comparison from the homology of
`τ≥q τ<q+1 A` to the original `q`th homology of `A`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace DerivedCategory.Plus

variable {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory D]

/-- The original lower-truncation projection preserves homology in its boundary degree. -/
theorem isIso_homology_truncGEπ (A : Plus D) (q : ℤ) :
    IsIso ((homologyFunctor D q).map
      (((TStructure.t (C := D)).truncGEπ q).app A)) := by
  let t := TStructure.t (C := D)
  let T := (ι.mapTriangle).obj ((t.triangleLTGE q).obj A)
  let H := DerivedCategory.homologyFunctor D 0
  have hT : T ∈ distTriang (DerivedCategory D) :=
    ι.map_distinguished _ (t.triangleLTGE_distinguished q A)
  have h₀ : IsZero ((H.shift q).obj T.obj₁) := by
    change IsZero ((homologyFunctor D q).obj ((t.truncLT q).obj A))
    exact isZero_homology_of_isLE _ (q - 1) q (by omega)
  have h₁ : IsZero ((H.shift (q + 1)).obj T.obj₁) := by
    change IsZero ((homologyFunctor D (q + 1)).obj ((t.truncLT q).obj A))
    exact isZero_homology_of_isLE _ (q - 1) (q + 1) (by omega)
  haveI : Mono ((H.shift q).map T.mor₂) :=
    (H.homologySequence_mono_shift_map_mor₂_iff T hT q).2 (h₀.eq_zero_of_src _)
  haveI : Epi ((H.shift q).map T.mor₂) :=
    (H.homologySequence_epi_shift_map_mor₂_iff T hT q (q + 1) rfl).2
      (h₁.eq_zero_of_tgt _)
  change IsIso ((H.shift q).map T.mor₂)
  infer_instance

/-- The original upper-truncation inclusion preserves homology below its cutoff. -/
theorem isIso_homology_truncLTι (A : Plus D) (q : ℤ) :
    IsIso ((homologyFunctor D q).map
      (((TStructure.t (C := D)).truncLTι (q + 1)).app A)) := by
  let t := TStructure.t (C := D)
  let T := (ι.mapTriangle).obj ((t.triangleLTGE (q + 1)).obj A)
  let H := DerivedCategory.homologyFunctor D 0
  have hT : T ∈ distTriang (DerivedCategory D) :=
    ι.map_distinguished _ (t.triangleLTGE_distinguished (q + 1) A)
  have h₀ : IsZero ((H.shift q).obj T.obj₃) := by
    change IsZero ((homologyFunctor D q).obj ((t.truncGE (q + 1)).obj A))
    exact isZero_homology_of_isGE _ (q + 1) q (by omega)
  have h₁ : IsZero ((H.shift (q - 1)).obj T.obj₃) := by
    change IsZero ((homologyFunctor D (q - 1)).obj ((t.truncGE (q + 1)).obj A))
    exact isZero_homology_of_isGE _ (q + 1) (q - 1) (by omega)
  haveI : Epi ((H.shift q).map T.mor₁) :=
    (H.homologySequence_epi_shift_map_mor₁_iff T hT q).2 (h₀.eq_zero_of_tgt _)
  haveI : Mono ((H.shift q).map T.mor₁) :=
    (H.homologySequence_mono_shift_map_mor₁_iff T hT (q - 1) q (by omega)).2
      (h₁.eq_zero_of_src _)
  change IsIso ((H.shift q).map T.mor₁)
  infer_instance

/-- The canonical boundary-degree homology comparison for the original lower truncation. -/
def homologyTruncGEIso (q : ℤ) :
    homologyFunctor D q ≅ (TStructure.t (C := D)).truncGE q ⋙ homologyFunctor D q := by
  let H := homologyFunctor D q
  let η := Functor.whiskerRight ((TStructure.t (C := D)).truncGEπ q) H
  haveI (A : Plus D) : IsIso (η.app A) := by
    change IsIso (H.map (((TStructure.t (C := D)).truncGEπ q).app A))
    exact isIso_homology_truncGEπ A q
  haveI : IsIso η := NatIso.isIso_of_isIso_app _
  exact (Functor.leftUnitor H).symm ≪≫ asIso η

/-- The canonical boundary-degree homology comparison for the original upper truncation. -/
def homologyTruncLTIso (q : ℤ) :
    (TStructure.t (C := D)).truncLT (q + 1) ⋙ homologyFunctor D q ≅ homologyFunctor D q := by
  let H := homologyFunctor D q
  let η := Functor.whiskerRight ((TStructure.t (C := D)).truncLTι (q + 1)) H
  haveI (A : Plus D) : IsIso (η.app A) := by
    change IsIso (H.map (((TStructure.t (C := D)).truncLTι (q + 1)).app A))
    exact isIso_homology_truncLTι A q
  haveI : IsIso η := NatIso.isIso_of_isIso_app _
  exact asIso η ≪≫ Functor.leftUnitor H

/-- The native functor retaining only the original cohomological degree `q`. -/
def cohomologySliceFunctor (q : ℤ) : Plus D ⥤ Plus D :=
  (TStructure.t (C := D)).truncLT (q + 1) ⋙ (TStructure.t (C := D)).truncGE q

/-- The homology of the single-degree interval is naturally its original homology. -/
def cohomologySliceHomologyIso (q : ℤ) :
    cohomologySliceFunctor (D := D) q ⋙ homologyFunctor D q ≅ homologyFunctor D q :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft ((TStructure.t (C := D)).truncLT (q + 1))
      (homologyTruncGEIso q).symm ≪≫ homologyTruncLTIso q

instance (A : Plus D) (q : ℤ) : ((cohomologySliceFunctor q).obj A).IsGE q := by
  change (TStructure.t (C := D)).IsGE
    (((TStructure.t (C := D)).truncGE q).obj
      (((TStructure.t (C := D)).truncLT (q + 1)).obj A)) q
  infer_instance

instance (A : Plus D) (q : ℤ) : ((cohomologySliceFunctor q).obj A).IsLE q := by
  change (TStructure.t (C := D)).IsLE
    (((TStructure.t (C := D)).truncGE q).obj
      (((TStructure.t (C := D)).truncLT (q + 1)).obj A)) q
  infer_instance

end DerivedCategory.Plus
