/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.MapHomologyOpposite
public import MathlibExt.Algebra.Homology.SpectralSequence.MapFunctorHom
public import MathlibExt.Algebra.Homology.SpectralSequence.Opposite

/-!
# Exact coefficient transport of opposite full spectral sequences

Mapping an opposite sequence by the opposite coefficient functor identifies
with taking the opposite of the mapped original sequence. The page comparison
is the identity on the mapped opposite complexes. Its successor compatibility
uses the canonical opposite-homology and coefficient-homology square.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD uP

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {P : Type uP} {c : ℤ → ComplexShape P} {r₀ : ℤ}
  (T : C ⥤ D) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]

/-- Exact coefficient transport preserves the original page homology. -/
local instance target_preservesHomology : T.PreservesHomology :=
  ((Functor.exact_tfae T).out 4 3).mp ⟨inferInstance, inferInstance⟩

/-- The opposite coefficient functor preserves finite limits by duality. -/
local instance targetOp_preservesFiniteLimits : PreservesFiniteLimits T.op :=
  preservesFiniteLimits_op T

/-- The opposite coefficient functor preserves finite colimits by duality. -/
local instance targetOp_preservesFiniteColimits : PreservesFiniteColimits T.op :=
  preservesFiniteColimits_op T

/-- The opposite exact coefficient functor preserves page homology. -/
local instance targetOp_preservesHomology : T.op.PreservesHomology :=
  ((Functor.exact_tfae T.op).out 4 3).mp ⟨inferInstance, inferInstance⟩

/-- The two opposite coefficient transports retain the same successor
homology comparison through the original inverse successor map. -/
theorem mapSpectralSequence_op_iso_hom (X : SpectralSequence C c r₀)
    (r r' : ℤ) (p : P) (hrr' : r + 1 = r') (hr : r₀ ≤ r) :
    ((T.op.mapSpectralSequence X.op).iso r r' p hrr' hr).hom =
      (((T.mapSpectralSequence X).op).iso r r' p hrr' hr).hom := by
  let S := (X.page r hr).sc p
  simp only [mapSpectralSequence_iso, SpectralSequence.op_iso,
    Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.op_hom,
    Iso.trans_inv, Functor.mapIso_inv, Functor.map_comp, op_comp]
  change (S.op.mapHomologyIso T.op).hom ≫
      (T.op.map S.homologyOpIso.hom ≫ (T.map (X.iso r r' p hrr' hr).inv).op) =
    (S.map T).homologyOpIso.hom ≫
      ((S.mapHomologyIso T).inv.op ≫ (T.map (X.iso r r' p hrr' hr).inv).op)
  rw [← Category.assoc, ShortComplex.mapHomologyIso_op_comparison, Category.assoc]

/-- Exact coefficient transport commutes with opposite full sequences using
identity page maps and the actual successor-homology comparison. -/
def mapSpectralSequenceOpIso (X : SpectralSequence C c r₀) :
    T.op.mapSpectralSequence X.op ≅ (T.mapSpectralSequence X).op where
  hom :=
    { hom r hr := 𝟙 _
      comm r r' p hrr' hr := by
        change HomologicalComplex.homologyMap (𝟙 _) p ≫ _ = _ ≫ 𝟙 _
        rw [HomologicalComplex.homologyMap_id, Category.id_comp, Category.comp_id]
        exact (mapSpectralSequence_op_iso_hom T X r r' p hrr' hr).symm }
  inv :=
    { hom r hr := 𝟙 _
      comm r r' p hrr' hr := by
        change HomologicalComplex.homologyMap (𝟙 _) p ≫ _ = _ ≫ 𝟙 _
        rw [HomologicalComplex.homologyMap_id, Category.id_comp, Category.comp_id]
        exact mapSpectralSequence_op_iso_hom T X r r' p hrr' hr }
  hom_inv_id := by
    apply SpectralSequence.hom_ext
    intro r hr
    exact Category.id_comp _
  inv_hom_id := by
    apply SpectralSequence.hom_ext
    intro r hr
    exact Category.id_comp _

/-- Every comparison component is the identity on the same mapped
opposite page complex. -/
@[simp]
theorem mapSpectralSequenceOpIso_hom_hom (X : SpectralSequence C c r₀)
    (r : ℤ) (hr : r₀ ≤ r) : (mapSpectralSequenceOpIso T X).hom.hom r hr = 𝟙 _ := rfl

/-- The opposite coefficient comparison is natural for all original full
morphisms, retaining the opposite mapped page maps. -/
@[reassoc]
theorem mapSpectralSequenceOpIso_naturality {X Y : SpectralSequence C c r₀} (φ : X ⟶ Y) :
    T.op.mapSpectralSequenceHom (SpectralSequence.opMap φ) ≫
        (mapSpectralSequenceOpIso T X).hom =
      (mapSpectralSequenceOpIso T Y).hom ≫
        SpectralSequence.opMap (T.mapSpectralSequenceHom φ) := by
  apply SpectralSequence.hom_ext
  intro r hr
  apply HomologicalComplex.Hom.ext
  funext p
  change (T.map ((φ.hom r hr).f p)).op ≫ 𝟙 _ =
    𝟙 _ ≫ (T.map ((φ.hom r hr).f p)).op
  simp only [Category.comp_id, Category.id_comp]

/-- Opposite before coefficient transport and opposite after transport
form naturally isomorphic functors on the opposite sequence category. -/
def mapSpectralSequenceOpFunctorIso :
    SpectralSequence.opFunctor (C := C) (c := c) (r₀ := r₀) ⋙
        T.op.mapSpectralSequenceFunctor ≅
      (T.mapSpectralSequenceFunctor (c := c) (r₀ := r₀)).op ⋙
        SpectralSequence.opFunctor (C := D) (c := c) (r₀ := r₀) :=
  NatIso.ofComponents (fun X => mapSpectralSequenceOpIso T (Opposite.unop X))
    (fun φ => mapSpectralSequenceOpIso_naturality T φ.unop)

end CategoryTheory.Functor
