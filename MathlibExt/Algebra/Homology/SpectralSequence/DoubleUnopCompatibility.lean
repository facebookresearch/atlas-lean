/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.OppositeProjection
public import MathlibExt.Algebra.Homology.SpectralSequence.OppositeEquivalence
public import MathlibExt.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Double-unop coefficient transport of opposite spectral sequences

The homology comparison of the double-opposite equivalence composes with
opposite homology to give unop homology. The mapped opposite sequence and
the unop sequence identify through identity page maps.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uK

namespace CategoryTheory.ShortComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]

local instance doubleUnop_additive : (unopUnop C).Additive where
  map_add := by
    intro X Y f g
    change (f + g).unop.unop = f.unop.unop + g.unop.unop
    rw [unop_add, unop_add]

local instance doubleUnop_preservesHomology : (unopUnop C).PreservesHomology := inferInstance

/-- The double-unop homology comparison followed by opposite homology
is the actual native unop homology comparison of the original short complex. -/
theorem mapHomologyIso_doubleUnop_op (S : ShortComplex Cᵒᵖ) :
    S.op.mapHomologyIso (unopUnop C) ≪≫ (unopUnop C).mapIso S.homologyOpIso =
      S.unop.homologyOpIso.unop := by
  let U := unopUnop C
  have hi : S.unop.opcyclesOpIso.hom.unop ≫ S.pOpcycles.unop = S.unop.iCycles := by
    have h := congrArg Quiver.Hom.unop S.unop.op_pOpcycles_opcyclesOpIso_hom
    simpa only [unop_comp, Quiver.Hom.unop_op] using h
  have hc : (S.op.mapCyclesIso U).hom ≫ U.map S.cyclesOpIso.hom =
      S.unop.opcyclesOpIso.hom.unop := by
    have hS : S.cyclesOpIso.hom ≫ S.pOpcycles.op = S.op.iCycles := by
      rw [← S.cyclesOpIso_inv_op_iCycles, Iso.hom_inv_id_assoc]
    apply (cancel_mono S.pOpcycles.unop).1
    change ((S.op.mapCyclesIso U).hom ≫ U.map S.cyclesOpIso.hom) ≫ U.map S.pOpcycles.op = _
    rw [Category.assoc, ← U.map_comp, hS, S.op.mapCyclesIso_hom_iCycles U, hi]
  have hp : S.unop.homologyπ ≫ S.unop.homologyOpIso.hom.unop =
      S.unop.opcyclesOpIso.hom.unop ≫ S.homologyι.unop := by
    have h := congrArg Quiver.Hom.unop S.unop.homologyOpIso_ι
    simpa only [unop_comp, Quiver.Hom.unop_op] using h
  apply Iso.ext
  apply (cancel_epi S.unop.homologyπ).1
  calc
    _ = (S.op.mapCyclesIso U).hom ≫ U.map S.op.homologyπ ≫ U.map S.homologyOpIso.hom := by
      rw [← Category.assoc, S.op.homologyπ_comp_mapHomologyIso_hom U, Category.assoc]
    _ = (S.op.mapCyclesIso U).hom ≫ U.map S.cyclesOpIso.hom ≫ U.map S.homologyι.op := by
      rw [← U.map_comp, S.homologyOpIso_π, U.map_comp]
    _ = S.unop.opcyclesOpIso.hom.unop ≫ S.homologyι.unop := by
      rw [← Category.assoc]
      change ((S.op.mapCyclesIso U).hom ≫ U.map S.cyclesOpIso.hom) ≫ S.homologyι.unop = _
      rw [hc]
    _ = S.unop.homologyπ ≫ S.unop.homologyOpIso.hom.unop := hp.symm

end CategoryTheory.ShortComplex

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {K : Type uK} {c : ℤ → ComplexShape K} {r₀ : ℤ}

local instance doubleUnop_sequence_additive : (unopUnop C).Additive where
  map_add := by
    intro X Y f g
    change (f + g).unop.unop = f.unop.unop + g.unop.unop
    rw [unop_add, unop_add]

local instance doubleUnop_sequence_preservesHomology :
    (unopUnop C).PreservesHomology := inferInstance

/-- Applying the native double-opposite coefficient equivalence to the
opposite full sequence gives the native unop sequence on the same original pages. -/
def mapDoubleUnopOpSpectralSequenceIso (X : SpectralSequence Cᵒᵖ c r₀) :
    (unopUnop C).mapSpectralSequence X.op ≅ X.unop := by
  let U := unopUnop C
  let φ : U.mapSpectralSequence X.op ⟶ X.unop :=
    { hom r hr := 𝟙 _
      comm r r' pq hrr' hr := by
        change HomologicalComplex.homologyMap (𝟙 _) pq ≫ _ = _ ≫ 𝟙 _
        rw [HomologicalComplex.homologyMap_id, Category.id_comp, Category.comp_id]
        simp only [CategoryTheory.SpectralSequence.op_iso,
          CategoryTheory.SpectralSequence.unop_iso, mapSpectralSequence_iso,
          Iso.trans_hom, Iso.symm_hom, Iso.op_hom, Iso.unop_hom,
          Functor.mapIso_hom, U.map_comp, Category.assoc]
        have h := congrArg Iso.hom
          (CategoryTheory.ShortComplex.mapHomologyIso_doubleUnop_op ((X.page r hr).sc pq))
        change (HomologicalComplex.mapHomologyFunctorIso pq U).hom.app ((X.page r hr).op) ≫
            U.map (((X.page r hr).homologyOp pq).hom) =
          ((X.page r hr).homologyUnop pq).hom at h
        rw [← Category.assoc, h] }
  letI : ∀ (r : ℤ) (hr : r₀ ≤ r), IsIso (φ.hom r hr) := fun r hr => by
    change IsIso (𝟙 _)
    infer_instance
  letI : IsIso φ := by exact CategoryTheory.SpectralSequence.isIso_of_isIso_hom φ
  exact asIso φ

/-- The full double-unop/op compatibility isomorphism acts identically
on the original native page complex. -/
@[simp]
theorem mapDoubleUnopOpSpectralSequenceIso_hom_hom (X : SpectralSequence Cᵒᵖ c r₀)
    (r : ℤ) (hr : r₀ ≤ r) :
    (mapDoubleUnopOpSpectralSequenceIso X).hom.hom r hr = 𝟙 _ := rfl

end CategoryTheory.Functor
