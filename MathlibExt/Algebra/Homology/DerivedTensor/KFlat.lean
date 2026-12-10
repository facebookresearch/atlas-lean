/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# K-flat complexes of modules

For a commutative ring R, use the native tensor total complex of integer-indexed cochain
complexes of R-modules. A K-flat complex sends every quasi-isomorphism to a quasi-isomorphism
under tensoring on either side. The quantification is over all integer cochain complexes,
including unbounded ones; no flatness of the coefficient complex is assumed.

The two-sided formulation records both tensor actions explicitly. Over a commutative ring
these are the two symmetric forms of the usual tensor-quasi-isomorphism definition of K-flatness.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.MonoidalCategory

universe u

namespace ModuleCat.DerivedTensor

/-- The integer cochain complexes of R-modules, with the native tensor-total structure. -/
abbrev Complex (R : Type u) [CommRing R] := CochainComplex (ModuleCat.{u} R) ℤ

variable {R : Type u} [CommRing R]

/-- An integer cochain complex of R-modules is K-flat if its left and right tensor actions
preserve every quasi-isomorphism of integer cochain complexes. This is input about the actual
tensor maps, not about any proposed comparison in the derived category. -/
class IsKFlat (K : Complex R) : Prop where
  tensorLeft {L L' : Complex R} (f : L ⟶ L') :
    QuasiIso f → QuasiIso (K ◁ f)
  tensorRight {L L' : Complex R} (f : L ⟶ L') :
    QuasiIso f → QuasiIso (f ▷ K)

instance {K L L' : Complex R} [IsKFlat K] (f : L ⟶ L') [QuasiIso f] :
    QuasiIso (K ◁ f) :=
  IsKFlat.tensorLeft f inferInstance

instance {K L L' : Complex R} [IsKFlat K] (f : L ⟶ L') [QuasiIso f] :
    QuasiIso (f ▷ K) :=
  IsKFlat.tensorRight f inferInstance

/-- The tensor unit complex is K-flat: its tensor actions are naturally isomorphic to identity. -/
instance tensorUnit_isKFlat : IsKFlat (𝟙_ (Complex R)) where
  tensorLeft {L L'} f hf := by
    letI : QuasiIso f := hf
    haveI : QuasiIso ((𝟙_ (Complex R) ◁ f) ≫ (λ_ L').hom) := by
      rw [leftUnitor_naturality]
      infer_instance
    exact HomologicalComplex.quasiIso_of_comp_right _ _
  tensorRight {L L'} f hf := by
    letI : QuasiIso f := hf
    haveI : QuasiIso ((f ▷ 𝟙_ (Complex R)) ≫ (ρ_ L').hom) := by
      rw [rightUnitor_naturality]
      infer_instance
    exact HomologicalComplex.quasiIso_of_comp_right _ _

/-- K-flatness is preserved by an isomorphism of the actual cochain complexes. -/
theorem isKFlat_of_iso {K K' : Complex R} (e : K ≅ K') [IsKFlat K] : IsKFlat K' where
  tensorLeft {L L'} f hf := by
    letI : QuasiIso f := hf
    have h : (e.hom ▷ L) ≫ (K' ◁ f) = (K ◁ f) ≫ (e.hom ▷ L') :=
      (whisker_exchange e.hom f).symm
    haveI : QuasiIso ((e.hom ▷ L) ≫ (K' ◁ f)) := by
      rw [h]
      infer_instance
    exact HomologicalComplex.quasiIso_of_comp_left _ _
  tensorRight {L L'} f hf := by
    letI : QuasiIso f := hf
    have h : (L ◁ e.hom) ≫ (f ▷ K') = (f ▷ K) ≫ (L' ◁ e.hom) :=
      whisker_exchange f e.hom
    haveI : QuasiIso ((L ◁ e.hom) ≫ (f ▷ K')) := by
      rw [h]
      infer_instance
    exact HomologicalComplex.quasiIso_of_comp_left _ _

/-- Isomorphic integer cochain complexes have the same K-flatness property. -/
theorem isKFlat_iff_of_iso {K K' : Complex R} (e : K ≅ K') : IsKFlat K ↔ IsKFlat K' :=
  ⟨fun h => by letI := h; exact isKFlat_of_iso e,
   fun h => by letI := h; exact isKFlat_of_iso e.symm⟩

/-- If both fixed factors are K-flat, tensoring a pair of quasi-isomorphisms is again a
quasi-isomorphism. Neither moving source nor moving target is assumed degreewise flat. -/
theorem tensorHom_quasiIso {K K' L L' : Complex R}
    [IsKFlat K] [IsKFlat L'] (f : K ⟶ K') (g : L ⟶ L')
    [QuasiIso f] [QuasiIso g] : QuasiIso (f ⊗ₘ g) := by
  rw [tensorHom_def']
  infer_instance

end ModuleCat.DerivedTensor
