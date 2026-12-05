/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.NativeLocalizedDiagramTensor

/-!
# The native monoidal realization before localization

Use the actual coend comparison in its original oplax direction. The associativity and
constant-zero-simplex unit equations provide the three coherence fields, and the native
co-Yoneda inverse makes the structure strong.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe w

open CategoryTheory Limits Opposite MonoidalCategory
open SSet.DerivedNativeRealizationTensor (diagramUnitIso)

namespace SSet.RealizationDiagonalGenerators

/-- Realization of the ordinary diagram unit via the literal constant zero-simplex diagram. -/
def ordinaryUnitIso : realization.obj (𝟙_ (SimplicialObject SSet.{w})) ≅ 𝟙_ SSet.{w} :=
  realization.mapIso diagramUnitIso ≪≫ realizationUnitIso

/-- Left unit with the ordinary source unit, using the same comparison and zero-simplex map. -/
theorem comparison_ordinary_left_unit (X : SimplicialObject SSet.{w}) :
    comparison (𝟙_ _) X ≫ (ordinaryUnitIso.{w}.hom ▷ realization.obj X) ≫
      (λ_ (realization.obj X)).hom = realization.map (λ_ X).hom := by
  let j := diagramUnitIso.{w}.hom
  have h := comparison_natural j (𝟙 X)
  rw [realization.map_id X, tensorHom_id, tensorHom_id] at h
  change realization.map (j ▷ X) ≫ comparison unitDiagram X =
    comparison (𝟙_ _) X ≫ (realization.map j ▷ realization.obj X) at h
  change comparison (𝟙_ _) X ≫
    ((realization.map j ≫ realizationUnitIso.{w}.hom) ▷ realization.obj X) ≫
    (λ_ (realization.obj X)).hom = _
  rw [comp_whiskerRight, Category.assoc]
  calc
    _ = realization.map (j ▷ X) ≫ comparison unitDiagram X ≫
        (realizationUnitIso.{w}.hom ▷ realization.obj X) ≫ (λ_ (realization.obj X)).hom := by
      simpa only [Category.assoc] using congrArg
        (fun k => k ≫ (realizationUnitIso.{w}.hom ▷ realization.obj X) ≫
          (λ_ (realization.obj X)).hom) h.symm
    _ = _ := by
      rw [comparison_left_unit, ← realization.map_comp]
      apply congrArg (fun f => realization.map f)
      change (j ▷ X) ≫ (diagramUnitIso.{w}.inv ▷ X) ≫ (λ_ X).hom = (λ_ X).hom
      rw [← comp_whiskerRight_assoc, diagramUnitIso.hom_inv_id, id_whiskerRight, Category.id_comp]

/-- Right unit with the ordinary source unit, using the same comparison and zero-simplex map. -/
theorem comparison_ordinary_right_unit (X : SimplicialObject SSet.{w}) :
    comparison X (𝟙_ _) ≫ (realization.obj X ◁ ordinaryUnitIso.{w}.hom) ≫
      (ρ_ (realization.obj X)).hom = realization.map (ρ_ X).hom := by
  let j := diagramUnitIso.{w}.hom
  have h := comparison_natural (𝟙 X) j
  rw [realization.map_id X, id_tensorHom, id_tensorHom] at h
  change realization.map (X ◁ j) ≫ comparison X unitDiagram =
    comparison X (𝟙_ _) ≫ (realization.obj X ◁ realization.map j) at h
  change comparison X (𝟙_ _) ≫
    (realization.obj X ◁ (realization.map j ≫ realizationUnitIso.{w}.hom)) ≫
    (ρ_ (realization.obj X)).hom = _
  rw [whiskerLeft_comp, Category.assoc]
  calc
    _ = realization.map (X ◁ j) ≫ comparison X unitDiagram ≫
        (realization.obj X ◁ realizationUnitIso.{w}.hom) ≫ (ρ_ (realization.obj X)).hom := by
      simpa only [Category.assoc] using congrArg
        (fun k => k ≫ (realization.obj X ◁ realizationUnitIso.{w}.hom) ≫
          (ρ_ (realization.obj X)).hom) h.symm
    _ = _ := by
      rw [comparison_right_unit, ← realization.map_comp]
      apply congrArg (fun f => realization.map f)
      change (X ◁ j) ≫ (X ◁ diagramUnitIso.{w}.inv) ≫ (ρ_ X).hom = (ρ_ X).hom
      rw [← whiskerLeft_comp_assoc, diagramUnitIso.hom_inv_id, whiskerLeft_id, Category.id_comp]

/-- The oplax structure uses the forward, not the inverse, binary coend comparison. -/
@[instance_reducible]
def realizationOplax : realization.{w}.OplaxMonoidal where
  η := ordinaryUnitIso.hom
  δ := comparison
  δ_natural_left f X := by
    have h := comparison_natural f (𝟙 X)
    rw [realization.map_id X, tensorHom_id, tensorHom_id] at h
    exact h.symm
  δ_natural_right X f := by
    have h := comparison_natural (𝟙 X) f
    rw [realization.map_id X, id_tensorHom, id_tensorHom] at h
    exact h.symm
  oplax_associativity := comparison_associativity
  oplax_left_unitality X := by
    apply (cancel_mono (λ_ (realization.obj X)).hom).mp
    rw [Iso.inv_hom_id, Category.assoc, Category.assoc, comparison_ordinary_left_unit,
      ← realization.map_comp, Iso.inv_hom_id, realization.map_id]
  oplax_right_unitality X := by
    apply (cancel_mono (ρ_ (realization.obj X)).hom).mp
    rw [Iso.inv_hom_id, Category.assoc, Category.assoc, comparison_ordinary_right_unit,
      ← realization.map_comp, Iso.inv_hom_id, realization.map_id]

/-- The checked oplax coherence and native comparison isomorphisms give strong monoidality. -/
@[instance_reducible]
def realizationMonoidal : realization.{w}.Monoidal := by
  letI := realizationOplax.{w}
  letI : IsIso (Functor.OplaxMonoidal.η realization.{w}) :=
    inferInstanceAs (IsIso ordinaryUnitIso.{w}.hom)
  letI (X Y : SimplicialObject SSet.{w}) : IsIso (Functor.OplaxMonoidal.δ realization X Y) := by
    change IsIso (comparison X Y)
    rw [comparison_eq_iso_hom]
    infer_instance
  exact Functor.Monoidal.ofOplaxMonoidal realization.{w}

/-- The monoidal structure retains the exact forward coend comparison. -/
theorem realizationMonoidal_δ (X Y : SimplicialObject SSet.{w}) :
    letI := realizationMonoidal.{w}
    Functor.OplaxMonoidal.δ realization X Y = comparison X Y := rfl

/-- The unit map retains the literal zero-simplex comparison. -/
theorem realizationMonoidal_η :
    letI := realizationMonoidal.{w}
    Functor.OplaxMonoidal.η realization.{w} = ordinaryUnitIso.hom := rfl

end SSet.RealizationDiagonalGenerators
