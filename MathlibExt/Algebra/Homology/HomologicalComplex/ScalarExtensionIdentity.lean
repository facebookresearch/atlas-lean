/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.ScalarExtensionComposition
public import MathlibExt.Algebra.Homology.ShortComplex.LeftHomologyFunctorIso
public import MathlibExt.Algebra.Homology.ShortComplex.LeftHomologyComparison

/-!
# Identity scalar-extension homology comparison

The native identity scalar extension identifies to the original
module functor and original complex. The earned native cycles and
homology comparisons agree with these actual identity isomorphisms.
No chosen comparison is substituted for the native comparison.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct ModuleCat.ChangeOfRings

universe u v uC vC

namespace ModuleCat.ScalarBaseChange

variable (R : Type u) [CommRing R]
local notation "MC" => ModuleCat.{max u v} R

/-- The actual native scalar extension along identity is the original module functor. -/
def extensionIdIso : (ModuleCat.extendScalars (RingHom.id R) : MC ⥤ MC) ≅ 𝟭 MC :=
  ModuleCat.extendScalarsId R

/-- The actual identity-extension inverse inserts the original scalar unit. -/
@[simp] theorem extensionIdIso_inv_apply (M : MC) (m : M) :
    (extensionIdIso R).inv.app M m = (1 : R) ⊗ₜ[R,RingHom.id R] m :=
  ModuleCat.extendScalarsId_inv_app_apply M m

/-- The identity-extension comparison evaluates the actual unit pure tensor. -/
@[simp] theorem extensionIdIso_hom_one_tmul (M : MC) (m : M) :
    (extensionIdIso R).hom.app M ((1 : R) ⊗ₜ[R,RingHom.id R] m) = m :=
  ModuleCat.extendScalarsId_hom_app_one_tmul M m

end ModuleCat.ScalarBaseChange

namespace CategoryTheory.ShortComplex

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [Abelian C] (S : ShortComplex C)

/-- The native cycles comparison for the actual identity functor is identity. -/
theorem mapCyclesIso_id_hom : (S.mapCyclesIso (𝟭 C)).hom = 𝟙 S.cycles := by
  apply (cancel_mono S.iCycles).mp
  simpa only [Functor.id_map, Category.id_comp] using mapCyclesIso_hom_iCycles S (𝟭 C)

/-- The native homology comparison for the actual identity functor is identity. -/
theorem mapHomologyIso_id_hom : (S.mapHomologyIso (𝟭 C)).hom = 𝟙 S.homology := by
  apply (cancel_epi S.homologyπ).mp
  rw [mapHomologyIso_homologyπ, mapCyclesIso_id_hom]
  simp only [Functor.id_map, Category.id_comp, Category.comp_id]

end CategoryTheory.ShortComplex

namespace HomologicalComplex.ScalarBaseChange

variable {R : Type u} [CommRing R]
local notation "MC" => ModuleCat.{max u v} R
local notation "Ch" => ChainComplex MC ℕ

/-- The actual complex obtained by identity scalar extension identifies to the original complex. -/
def extensionIdComplexIso (K : Ch) : (extension (RingHom.id R)).obj K ≅ K :=
  Hom.isoOfComponents
    (fun n => (ModuleCat.ScalarBaseChange.extensionIdIso R).app (K.X n))
    (fun i j _ => ((ModuleCat.ScalarBaseChange.extensionIdIso R).hom.naturality (K.d i j)).symm)

/-- Every original chain map commutes with the actual identity-extension comparison. -/
@[reassoc]
theorem extensionIdComplexIso_naturality {K L : Ch} (g : K ⟶ L) :
    (extension (RingHom.id R)).map g ≫ (extensionIdComplexIso L).hom =
      (extensionIdComplexIso K).hom ≫ g := by
  ext n
  exact (ModuleCat.ScalarBaseChange.extensionIdIso R).hom.naturality (g.f n)

variable (K : Ch)
  (hX : ∀ n : ℕ, Module.Flat R (K.X n))
  (hH : ∀ n : ℕ, Module.Flat R (K.homology n))

/-- The earned native homology comparison agrees with actual identity scalar cancellation. -/
theorem scalarExtensionHomologyIso_id (n : ℕ) :
    homologyMap (extensionIdComplexIso K).hom n =
      (scalarExtensionHomologyIso (RingHom.id R) K hX hH n).hom ≫
        (ModuleCat.ScalarBaseChange.extensionIdIso R).hom.app (K.homology n) := by
  letI := extension_preservesLeftHomology (RingHom.id R) K hX hH n
  have h := ShortComplex.mapHomologyIso_natIso_hom (K.sc n)
    (ModuleCat.ScalarBaseChange.extensionIdIso R)
  rw [ShortComplex.mapHomologyIso_id_hom, Category.comp_id] at h
  exact h

/-- The actual cycles comparison agrees with the same native identity scalar cancellation. -/
theorem scalarExtensionCyclesIso_id (n : ℕ) :
    cyclesMap (extensionIdComplexIso K).hom n =
      (scalarExtensionCyclesIso (RingHom.id R) K hX hH n).hom ≫
        (ModuleCat.ScalarBaseChange.extensionIdIso R).hom.app (K.cycles n) := by
  letI := extension_preservesLeftHomology (RingHom.id R) K hX hH n
  have h := ShortComplex.mapCyclesIso_natIso_hom (K.sc n)
    (ModuleCat.ScalarBaseChange.extensionIdIso R)
  rw [ShortComplex.mapCyclesIso_id_hom, Category.comp_id] at h
  exact h

end HomologicalComplex.ScalarBaseChange
