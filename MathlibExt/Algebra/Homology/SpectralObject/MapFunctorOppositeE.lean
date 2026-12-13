/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.MapFunctorOpposite
public import MathlibExt.Algebra.Homology.SpectralObject.OppositeE

/-!
# Exact coefficient transport of opposite interval homology

The interval functors and connecting components of opposite coefficient
transport are the same original mapped components. The canonical reversed
short-complex comparison commutes with coefficient transport through equality
transport. Its homology square follows from the original projection and
inclusion comparison for opposite homology.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

namespace CategoryTheory.Abelian.SpectralObject

variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
  {I : Type*} [Preorder I]
  (T : C ⥤ D) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]

/-- Exact coefficient transport preserves interval homology. -/
local instance interval_preservesHomology : T.PreservesHomology :=
  ((Functor.exact_tfae T).out 4 3).mp ⟨inferInstance, inferInstance⟩

/-- The opposite exact coefficient functor preserves finite limits. -/
local instance intervalOp_preservesFiniteLimits : PreservesFiniteLimits T.op :=
  preservesFiniteLimits_op T

/-- The opposite exact coefficient functor preserves finite colimits. -/
local instance intervalOp_preservesFiniteColimits : PreservesFiniteColimits T.op :=
  preservesFiniteColimits_op T

/-- Opposite coefficient transport preserves the same interval homology. -/
local instance intervalOp_preservesHomology : T.op.PreservesHomology :=
  ((Functor.exact_tfae T.op).out 4 3).mp ⟨inferInstance, inferInstance⟩

/-- Mapping the opposite spectral object and taking the opposite of the mapped
object have the same interval functors and connecting components. -/
def mapFunctorOpIso (X : SpectralObject C I) :
    X.op.mapFunctor T.op ≅ (X.mapFunctor T).op := Iso.refl _

variable {i₀ i₁ i₂ i₃ : I} (f₁ : i₀ ⟶ i₁) (f₂ : i₁ ⟶ i₂) (f₃ : i₂ ⟶ i₃)
  (n₀ n₁ n₂ : ℤ) (hn₁ : n₀ + 1 = n₁) (hn₂ : n₁ + 1 = n₂)

/-- The original reversed short-complex comparison commutes with mapping by
the opposite coefficient functor; all equality transports keep their endpoints. -/
theorem map_opShortComplexIso_hom (X : SpectralObject C I) :
    (T.op.mapShortComplex).map
        (opShortComplexIso f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ X).hom =
      (opShortComplexIso f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ (X.mapFunctor T)).hom := by
  have hmap : ∀ {A B : ShortComplex Cᵒᵖ} (h : A = B),
      (T.op.mapShortComplex).map (eqToHom h) =
        eqToHom (congrArg (T.op.mapShortComplex).obj h) := by
    intro A B h
    cases h
    simpa only [eqToHom_refl] using (T.op.mapShortComplex).map_id A
  change (T.op.mapShortComplex).map
      (eqToHom (op_shortComplex_eq f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ X)) = _
  exact hmap (op_shortComplex_eq f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ X)

/-- The actual coefficient and opposite E-object comparisons commute through
the original short-complex homology maps and the opposite-homology comparison. -/
theorem mapFunctorEIso_op_comparison (X : SpectralObject C I) :
    (mapFunctorEIso X.op T.op
        ((orderDualEquivalence I).inverse.map f₃.op)
        ((orderDualEquivalence I).inverse.map f₂.op)
        ((orderDualEquivalence I).inverse.map f₁.op)
        (-n₂) (-n₁) (-n₀) (by omega) (by omega)).hom ≫
      T.op.map (opEIso f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ X).hom =
    (opEIso f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ (X.mapFunctor T)).hom ≫
      (mapFunctorEIso X T f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂).inv.op := by
  let S := X.shortComplex f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂
  let R := X.op.shortComplex
    ((orderDualEquivalence I).inverse.map f₃.op)
    ((orderDualEquivalence I).inverse.map f₂.op)
    ((orderDualEquivalence I).inverse.map f₁.op)
    (-n₂) (-n₁) (-n₀) (by omega) (by omega)
  let e := opShortComplexIso f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ X
  let e' := opShortComplexIso f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ (X.mapFunctor T)
  have he : (T.op.mapShortComplex).map e.hom = e'.hom :=
    map_opShortComplexIso_hom T f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ X
  change (R.mapHomologyIso T.op).hom ≫
      T.op.map (ShortComplex.homologyMap e.hom ≫ S.homologyOpIso.hom) =
    (ShortComplex.homologyMap e'.hom ≫ (S.map T).homologyOpIso.hom) ≫
      (S.mapHomologyIso T).inv.op
  rw [T.op.map_comp, ← Category.assoc,
    ← ShortComplex.mapHomologyIso_hom_naturality e.hom T.op,
    Category.assoc, ShortComplex.mapHomologyIso_op_comparison S T,
    ← Category.assoc, he]

end CategoryTheory.Abelian.SpectralObject
