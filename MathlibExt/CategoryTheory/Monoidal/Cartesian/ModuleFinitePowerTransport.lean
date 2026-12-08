/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleFinitePowerFunctor
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleFunctor
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleCarrierTransport

/-!
# Transport of chosen finite powers of internal modules

A strong monoidal functor between Cartesian monoidal categories preserves the ambient finite
fans. Its native transport of internal modules therefore commutes with chosen finite powers,
including the prescribed terminal-carrier module at rank zero. Both paths use the transported
ring of scalars.
-/

public noncomputable section

open CategoryTheory Limits

namespace CategoryTheory.ModuleObjCat.FinitePower

universe u v u' v'

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {D : Type u'} [Category.{v'} D] [CartesianMonoidalCategory D] [BraidedCategory D]
  (F : C ⥤ D) [F.Monoidal] (R : RingObjCat C)
  (Z : ModuleObjCat R.X) (hZ : IsTerminal Z.X) (n : ℕ)

local notation "G" => F.mapModuleObj R
local notation "Z'" => Functor.obj (Functor.mapModuleObj F R) Z
local notation "hZ'" => IsTerminal.isTerminalObj F Z.X hZ

variable (M : ModuleObjCat R.X)

private def sourceFanLimit :
    IsLimit (Fan.mk (F.obj (power M Z n).X) (fun i : Fin n ↦ F.map (projection M Z n i).hom)) :=
  isLimitFanMkObjOfIsLimit F (fun _ : Fin n ↦ M.X) _ (carrierIsLimit M Z hZ n)

private def carrierIso : F.obj (power M Z n).X ≅ (power ((G).obj M) Z' n).X :=
  (sourceFanLimit F R Z hZ n M).conePointUniqueUpToIso (carrierIsLimit ((G).obj M) Z' hZ' n)

private def comparisonHom : (G).obj (power M Z n) ⟶ power ((G).obj M) Z' n :=
  moduleLift ((G).obj M) Z' hZ' n (fun i ↦ (G).map (projection M Z n i))

private theorem comparisonHom_projection (i : Fin n) :
    comparisonHom F R Z hZ n M ≫ projection ((G).obj M) Z' n i =
      (G).map (projection M Z n i) := by
  apply hom_ext
  rw [comp_hom, comparisonHom, moduleLift_hom, carrierLift_projection]

private def comparisonComponent : (G).obj (power M Z n) ≅ power ((G).obj M) Z' n := by
  let e := carrierIso F R Z hZ n M
  let f := comparisonHom F R Z hZ n M
  have he : e.hom = f.hom := by
    apply (carrierIsLimit ((G).obj M) Z' hZ' n).hom_ext
    rintro ⟨i⟩
    exact (IsLimit.conePointUniqueUpToIso_hom_comp
      (sourceFanLimit F R Z hZ n M) (carrierIsLimit ((G).obj M) Z' hZ' n) ⟨i⟩).trans
      (congrArg Hom.hom (comparisonHom_projection F R Z hZ n M i)).symm
  exact isoOfCarrier
    { hom := f.hom
      inv := e.inv
      hom_inv_id := he ▸ e.hom_inv_id
      inv_hom_id := he ▸ e.inv_hom_id }
    (linear := f.isModuleObjHom)

/-- Transport by `mapModuleObj` commutes with the chosen power functor, using the transported
terminal-carrier module as the zeroth power. -/
def mapPowerIso : powerFunctor Z hZ n ⋙ G ≅ G ⋙ powerFunctor Z' hZ' n :=
  NatIso.ofComponents (comparisonComponent F R Z hZ n) (by
    intro M N f
    apply (moduleIsLimit ((G).obj N) Z' hZ' n).hom_ext
    rintro ⟨i⟩
    let fm : (G).obj (power M Z n) ⟶ (G).obj (power N Z n) :=
      (G).map ((powerFunctor Z hZ n).map f)
    let mf : power ((G).obj M) Z' n ⟶ power ((G).obj N) Z' n :=
      (powerFunctor Z' hZ' n).map ((G).map f)
    let p := projection ((G).obj N) Z' n i
    change (fm ≫ comparisonHom F R Z hZ n N) ≫ p =
      (comparisonHom F R Z hZ n M ≫ mf) ≫ p
    have e₁ : fm ≫ (G).map (projection N Z n i) =
        (G).map (projection M Z n i) ≫ (G).map f :=
      ((G).map_comp ((powerFunctor Z hZ n).map f) (projection N Z n i)).symm.trans
        ((congrArg (G).map (powerFunctor_map_projection Z hZ n f i)).trans
          ((G).map_comp (projection M Z n i) f))
    have e₂ : mf ≫ p = projection ((G).obj M) Z' n i ≫ (G).map f :=
      powerFunctor_map_projection Z' hZ' n ((G).map f) i
    calc
      _ = fm ≫ (comparisonHom F R Z hZ n N ≫ p) := Category.assoc ..
      _ = fm ≫ (G).map (projection N Z n i) :=
        congrArg (fm ≫ ·) (comparisonHom_projection F R Z hZ n N i)
      _ = (G).map (projection M Z n i) ≫ (G).map f := e₁
      _ = (comparisonHom F R Z hZ n M ≫ projection ((G).obj M) Z' n i) ≫ (G).map f :=
        congrArg (· ≫ (G).map f) (comparisonHom_projection F R Z hZ n M i).symm
      _ = comparisonHom F R Z hZ n M ≫ (mf ≫ p) :=
        (Category.assoc ..).trans (congrArg (comparisonHom F R Z hZ n M ≫ ·) e₂.symm)
      _ = _ := (Category.assoc ..).symm)

/-- The forward comparison is precisely the lift of the transported module projections. -/
theorem mapPowerIso_hom_app : (mapPowerIso F R Z hZ n).hom.app M =
    moduleLift ((G).obj M) Z' hZ' n (fun i ↦ (G).map (projection M Z n i)) := by
  apply hom_ext
  rfl

/-- The inverse comparison reads its coordinates through the original transported projections. -/
theorem mapPowerIso_inv_projection (i : Fin n) :
    ((mapPowerIso F R Z hZ n).inv.app M).hom ≫ F.map (projection M Z n i).hom =
      (projection ((G).obj M) Z' n i).hom :=
  IsLimit.conePointUniqueUpToIso_inv_comp
    (sourceFanLimit F R Z hZ n M) (carrierIsLimit ((G).obj M) Z' hZ' n) ⟨i⟩

end CategoryTheory.ModuleObjCat.FinitePower
