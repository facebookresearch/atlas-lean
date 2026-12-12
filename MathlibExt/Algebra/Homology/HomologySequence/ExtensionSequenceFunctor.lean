/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import MathlibExt.Algebra.Homology.HomologySequence.ComparisonKernel

/-!
# Functorial cohomology extension sequences

For adjacent indices in any complex shape, the compressed homology
sequence of a short exact sequence is functorial in the short exact sequence. Its maps have the preceding cokernel,
first-complex homology and homology-kernel components.

The functor takes values in the category of short exact sequences.
Isomorphisms of the short exact sequences induce isomorphisms of their
extensions, with identity, composition and change-of-sequence squares.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace HomologicalComplex.HomologySequence.ComparisonKernel

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι}
  {S T U : ShortComplex (HomologicalComplex C c)}

@[simp]
theorem extensionSequenceMap_τ₁ (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)
    (i j : ι) (hij : c.Rel i j) :
    (extensionSequenceMap φ hS hT i j hij).τ₁ = cokernelMap φ i := rfl

@[simp]
theorem extensionSequenceMap_τ₂ (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)
    (i j : ι) (hij : c.Rel i j) :
    (extensionSequenceMap φ hS hT i j hij).τ₂ =
      HomologicalComplex.homologyMap φ.τ₁ j := rfl

@[simp]
theorem extensionSequenceMap_τ₃ (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)
    (i j : ι) (hij : c.Rel i j) :
    (extensionSequenceMap φ hS hT i j hij).τ₃ = kernelMap φ j := rfl

/-- The identity of a short exact sequence induces the identity extension map. -/
@[simp]
theorem extensionSequenceMap_id (S : ShortComplex (HomologicalComplex C c))
    (hS : S.ShortExact) (i j : ι) (hij : c.Rel i j) :
    extensionSequenceMap (𝟙 S) hS hS i j hij = 𝟙 (extensionSequence S hS i j hij) := by
  apply ShortComplex.hom_ext
  · exact cokernelMap_id S i
  · change HomologicalComplex.homologyMap (𝟙 S.X₁) j = 𝟙 _
    simp only [HomologicalComplex.homologyMap_id]
  · exact kernelMap_id S j

/-- Composition is preserved on all three terms of the extension sequence. -/
@[reassoc]
theorem extensionSequenceMap_comp (φ : S ⟶ T) (ψ : T ⟶ U)
    (hS : S.ShortExact) (hT : T.ShortExact) (hU : U.ShortExact)
    (i j : ι) (hij : c.Rel i j) :
    extensionSequenceMap (φ ≫ ψ) hS hU i j hij =
      extensionSequenceMap φ hS hT i j hij ≫ extensionSequenceMap ψ hT hU i j hij := by
  apply ShortComplex.hom_ext
  · exact cokernelMap_comp φ ψ i
  · change HomologicalComplex.homologyMap ((φ ≫ ψ).τ₁) j =
      HomologicalComplex.homologyMap φ.τ₁ j ≫ HomologicalComplex.homologyMap ψ.τ₁ j
    rw [ShortComplex.comp_τ₁, HomologicalComplex.homologyMap_comp]
  · exact kernelMap_comp φ ψ j

/-- The compressed homology sequence as a functor on short exact sequences. -/
def extensionSequenceFunctor (i j : ι) (hij : c.Rel i j) :
    ShortExactSequence (HomologicalComplex C c) ⥤ ShortComplex C where
  obj S := extensionSequence S.obj S.property i j hij
  map {S T} φ := extensionSequenceMap φ.hom S.property T.property i j hij
  map_id S := extensionSequenceMap_id S.obj S.property i j hij
  map_comp {S T U} φ ψ :=
    extensionSequenceMap_comp φ.hom ψ.hom S.property T.property U.property i j hij

@[simp]
theorem extensionSequenceFunctor_obj (i j : ι) (hij : c.Rel i j)
    (S : ShortExactSequence (HomologicalComplex C c)) :
    (extensionSequenceFunctor i j hij).obj S = extensionSequence S.obj S.property i j hij := rfl

@[simp]
theorem extensionSequenceFunctor_map (i j : ι) (hij : c.Rel i j)
    {S T : ShortExactSequence (HomologicalComplex C c)} (φ : S ⟶ T) :
    (extensionSequenceFunctor i j hij).map φ =
      extensionSequenceMap φ.hom S.property T.property i j hij := rfl

/-- The same functor takes values in the category of short exact sequences. -/
def shortExactExtensionSequenceFunctor (i j : ι) (hij : c.Rel i j) :
    ShortExactSequence (HomologicalComplex C c) ⥤ ShortExactSequence C :=
  (ShortComplex.shortExact C).lift (extensionSequenceFunctor i j hij)
    (fun S => extensionSequence_shortExact S.obj S.property i j hij)

@[simp]
theorem shortExactExtensionSequenceFunctor_obj (i j : ι) (hij : c.Rel i j)
    (S : ShortExactSequence (HomologicalComplex C c)) :
    ((shortExactExtensionSequenceFunctor i j hij).obj S).obj =
      extensionSequence S.obj S.property i j hij := rfl

@[simp]
theorem shortExactExtensionSequenceFunctor_map (i j : ι) (hij : c.Rel i j)
    {S T : ShortExactSequence (HomologicalComplex C c)} (φ : S ⟶ T) :
    ((shortExactExtensionSequenceFunctor i j hij).map φ).hom =
      extensionSequenceMap φ.hom S.property T.property i j hij := rfl

/-- An isomorphism of the short exact sequences transports the extension sequence. -/
def extensionSequenceIso (e : S ≅ T) (hS : S.ShortExact) (hT : T.ShortExact)
    (i j : ι) (hij : c.Rel i j) :
    extensionSequence S hS i j hij ≅ extensionSequence T hT i j hij :=
  (extensionSequenceFunctor (C := C) i j hij).mapIso
    ((ShortComplex.shortExact (HomologicalComplex C c)).isoMk
      (X := ⟨S, hS⟩) (Y := ⟨T, hT⟩) e)

@[simp]
theorem extensionSequenceIso_hom (e : S ≅ T) (hS : S.ShortExact) (hT : T.ShortExact)
    (i j : ι) (hij : c.Rel i j) :
    (extensionSequenceIso e hS hT i j hij).hom =
      extensionSequenceMap e.hom hS hT i j hij := rfl

@[simp]
theorem extensionSequenceIso_inv (e : S ≅ T) (hS : S.ShortExact) (hT : T.ShortExact)
    (i j : ι) (hij : c.Rel i j) :
    (extensionSequenceIso e hS hT i j hij).inv =
      extensionSequenceMap e.inv hT hS i j hij := rfl

@[simp]
theorem extensionSequenceIso_refl (S : ShortComplex (HomologicalComplex C c))
    (hS : S.ShortExact) (i j : ι) (hij : c.Rel i j) :
    extensionSequenceIso (Iso.refl S) hS hS i j hij =
      Iso.refl (extensionSequence S hS i j hij) := by
  apply Iso.ext
  exact extensionSequenceMap_id S hS i j hij

@[simp]
theorem extensionSequenceIso_trans (e : S ≅ T) (e' : T ≅ U)
    (hS : S.ShortExact) (hT : T.ShortExact) (hU : U.ShortExact)
    (i j : ι) (hij : c.Rel i j) :
    extensionSequenceIso (e ≪≫ e') hS hU i j hij =
      extensionSequenceIso e hS hT i j hij ≪≫ extensionSequenceIso e' hT hU i j hij := by
  apply Iso.ext
  exact extensionSequenceMap_comp e.hom e'.hom hS hT hU i j hij

@[simp]
theorem extensionSequenceIso_symm (e : S ≅ T) (hS : S.ShortExact) (hT : T.ShortExact)
    (i j : ι) (hij : c.Rel i j) :
    extensionSequenceIso e.symm hT hS i j hij =
      (extensionSequenceIso e hS hT i j hij).symm := rfl

/-- A commutative change-of-sequence square remains commutative after extension. -/
@[reassoc]
theorem extensionSequenceIso_naturality
    {S' T' : ShortComplex (HomologicalComplex C c)}
    (φ : S ⟶ T) (ψ : S' ⟶ T') (eS : S ≅ S') (eT : T ≅ T')
    (h : eS.hom ≫ ψ = φ ≫ eT.hom)
    (hS : S.ShortExact) (hT : T.ShortExact) (hS' : S'.ShortExact) (hT' : T'.ShortExact)
    (i j : ι) (hij : c.Rel i j) :
    (extensionSequenceIso eS hS hS' i j hij).hom ≫ extensionSequenceMap ψ hS' hT' i j hij =
      extensionSequenceMap φ hS hT i j hij ≫ (extensionSequenceIso eT hT hT' i j hij).hom := by
  rw [extensionSequenceIso_hom, extensionSequenceIso_hom,
    ← extensionSequenceMap_comp, ← extensionSequenceMap_comp, h]

end HomologicalComplex.HomologySequence.ComparisonKernel
