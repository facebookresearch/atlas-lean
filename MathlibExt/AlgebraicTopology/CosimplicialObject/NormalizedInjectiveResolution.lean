/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.CosimplicialObject.Normalization
public import MathlibExt.AlgebraicTopology.SimplicialObject.NormalizedProjectiveResolution
public import MathlibExt.CategoryTheory.Abelian.Injective.OpDuality
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Opposites

/-!
# Normalized injective resolutions detected after a conservative functor

A coaugmented cosimplicial object P in an abelian category C has its given normalized
cochain complex and a coaugmentation from P.left in degree zero. Raw degreewise injectivity
and an extra codegeneracy after an additive, homology-preserving, conservative functor F
make this coaugmentation an injective resolution.

Extra codegeneracy is represented by the existing native extra degeneracy of the opposite
augmented simplicial object after F.op. No separate contraction structure or comparison
certificate is assumed. The normalized complex and its coaugmentation use the canonical
cosimplicial normalization, native unop, and the given augmentation throughout. The
coaugmentation in C need not split. Object and morphism universes are independent.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite

universe uC vC uD vD

namespace AlgebraicTopology.NormalizedCoaugmentation

variable {C : Type uC} [Category.{vC} C] [Abelian C]

/-- The opposite of a coaugmented cosimplicial object uses native functor and natural
transformation opposites. Its point is op P.left and its simplicial object is P.right.op. -/
def oppositeAugmented (P : CosimplicialObject.Augmented C) :
    SimplicialObject.Augmented Cᵒᵖ where
  left := (cosimplicialSimplicialEquiv C).functor.obj (op P.right)
  right := op P.left
  hom := P.hom.op

/-- Native exact-shape unop retains the underlying unopped complex. The identity component
comparison connects it to the canonical cosimplicial-normalization functor. -/
def unopComplexIso (K : ChainComplex Cᵒᵖ ℕ) :
    K.unop ≅ (chainComplexUnopFunctor C).obj (op K) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j hij
    rfl)

/-- The exact-shape comparison is the identity in every cochain degree. -/
@[simp]
theorem unopComplexIso_hom_f (K : ChainComplex Cᵒᵖ ℕ) (n : ℕ) :
    (unopComplexIso K).hom.f n = 𝟙 _ := rfl

/-- The actual normalized cosimplicial complex, without replacing its raw cosimplicial object. -/
abbrev complex (P : CosimplicialObject.Augmented C) : CochainComplex C ℕ :=
  (normalizedCofaceMapComplex C).obj P.right

/-- The normalized coaugmentation is the native unop of the existing normalized augmentation.
The two native single-complex comparisons fix its degree-zero point. -/
def coaugmentation (P : CosimplicialObject.Augmented C) :
    (CochainComplex.single₀ C).obj P.left ⟶ complex P :=
  (single₀UnopIso P.left).hom ≫
    (unopComplexIso ((ChainComplex.single₀ Cᵒᵖ).obj (op P.left))).hom ≫
      (chainComplexUnopFunctor C).map
        (NormalizedAugmentation.augmentation (oppositeAugmented P)).op

/-- Degree zero is the given coaugmentation followed by the canonical normalized projection. -/
@[reassoc]
theorem coaugmentation_f_zero (P : CosimplicialObject.Augmented C) :
    (coaugmentation P).f 0 = P.hom.app (SimplexCategory.mk 0) ≫
      ((normalizedCofaceMapProjection C).app P.right).f 0 := by
  simp only [coaugmentation, HomologicalComplex.comp_f, single₀UnopIso_hom_f_zero,
    unopComplexIso_hom_f, chainComplexUnopFunctor_map_f, NormalizedAugmentation.augmentation,
    HomologicalComplex.comp_f, AlternatingFaceMapComplex.ε_app_f_zero,
    Category.id_comp, normalizedCofaceMapProjection_app_f]
  rfl

/-- The canonical normalized term is injective whenever every raw cosimplicial term is
injective. The proof reuses Moore degree projectivity in C.op and native injective duality. -/
theorem normalizedDegree_injective (P : CosimplicialObject.Augmented C)
    (hP : ∀ n : ℕ, Injective (P.right.obj (SimplexCategory.mk n))) (n : ℕ) :
    Injective ((complex P).X n) := by
  have hRaw (m : ℕ) : Projective
      ((oppositeAugmented P).left.obj (op (SimplexCategory.mk m))) :=
    (injective_iff_projective_op).mp (hP m)
  have hN := BisimplicialModule.normalizedDegree_projective Cᵒᵖ
    (oppositeAugmented P).left hRaw n
  change Injective
    ((((normalizedMooreComplex Cᵒᵖ).obj (oppositeAugmented P).left).X n).unop)
  exact (injective_iff_projective_op).mpr hN

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive]

/-- Extra codegeneracy after F is the native extra degeneracy of the transported opposite
augmented object. It is data, with all native face and degeneracy identities, not a
quasi-isomorphism or a splitting premise in C. -/
abbrev MappedExtraCodegeneracy (P : CosimplicialObject.Augmented C) :=
  SimplicialObject.Augmented.ExtraDegeneracy
    (NormalizedAugmentation.mapped F.op (oppositeAugmented P))

variable [F.PreservesHomology] [F.ReflectsIsomorphisms]

/-- An actual extra codegeneracy after F earns the quasi-isomorphism of the original
normalized coaugmentation. The proof uses the existing projective factory's augmentation
criterion, exactness of opposites, and native quasi-isomorphism transport. -/
theorem coaugmentation_quasiIso (P : CosimplicialObject.Augmented C)
    (ed : MappedExtraCodegeneracy F P) : QuasiIso (coaugmentation P) := by
  letI : PreservesFiniteLimits F := F.preservesFiniteLimits_of_preservesHomology
  letI : PreservesFiniteColimits F := F.preservesFiniteColimits_of_preservesHomology
  letI : PreservesFiniteLimits F.op := preservesFiniteLimits_op F
  letI : PreservesFiniteColimits F.op := preservesFiniteColimits_op F
  letI : F.op.PreservesHomology :=
    ((Functor.exact_tfae F.op).out 3 4).mpr ⟨inferInstance, inferInstance⟩
  letI : F.op.ReflectsIsomorphisms :=
    { reflects := fun f _ => by
        letI : IsIso (F.map f.unop) := by
          change IsIso ((F.op.map f).unop)
          infer_instance
        letI : IsIso f.unop := isIso_of_reflects_iso f.unop F
        exact (isIso_unop_iff f).mp inferInstance }
  have hP : QuasiIso (NormalizedAugmentation.augmentation (oppositeAugmented P)) :=
    SimplicialObject.Augmented.normalizedAugmentation_quasiIso_of_mapped_nativeExtraDegeneracy
      F.op (oppositeAugmented P) ed
  letI : QuasiIso (NormalizedAugmentation.augmentation (oppositeAugmented P)) := hP
  have hU : QuasiIso ((chainComplexUnopFunctor C).map
      (NormalizedAugmentation.augmentation (oppositeAugmented P)).op) :=
    chainComplexUnopFunctor_map_quasiIso C _
  have hS : QuasiIso ((single₀UnopIso P.left).hom ≫
      (unopComplexIso ((ChainComplex.single₀ Cᵒᵖ).obj (op P.left))).hom) :=
    inferInstance
  dsimp only [coaugmentation]
  rw [← Category.assoc]
  exact quasiIso_comp
    ((single₀UnopIso P.left).hom ≫
      (unopComplexIso ((ChainComplex.single₀ Cᵒᵖ).obj (op P.left))).hom)
    ((chainComplexUnopFunctor C).map
      (NormalizedAugmentation.augmentation (oppositeAugmented P)).op)
    (hφ := hS) (hφ' := hU)

end AlgebraicTopology.NormalizedCoaugmentation

namespace CategoryTheory.CosimplicialObject.Augmented

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [F.PreservesHomology] [F.ReflectsIsomorphisms]

/-- Raw injectivity and an actual after-F extra codegeneracy build the normalized injective
resolution. Its complex and coaugmentation are the canonical ones of the given diagram. -/
def normalizedInjectiveResolution (P : CosimplicialObject.Augmented C)
    (hP : ∀ n : ℕ, Injective (P.right.obj (SimplexCategory.mk n)))
    (ed : NormalizedCoaugmentation.MappedExtraCodegeneracy F P) :
    InjectiveResolution P.left where
  cocomplex := NormalizedCoaugmentation.complex P
  injective n := NormalizedCoaugmentation.normalizedDegree_injective P hP n
  hasHomology n := inferInstance
  ι := NormalizedCoaugmentation.coaugmentation P
  quasiIso := NormalizedCoaugmentation.coaugmentation_quasiIso F P ed

/-- The factory retains the canonical normalized cosimplicial complex. -/
@[simp]
theorem normalizedInjectiveResolution_cocomplex (P : CosimplicialObject.Augmented C)
    (hP : ∀ n : ℕ, Injective (P.right.obj (SimplexCategory.mk n)))
    (ed : NormalizedCoaugmentation.MappedExtraCodegeneracy F P) :
    (normalizedInjectiveResolution F P hP ed).cocomplex =
      (normalizedCofaceMapComplex C).obj P.right := rfl

/-- The factory retains the actual normalized coaugmentation. -/
@[simp]
theorem normalizedInjectiveResolution_ι (P : CosimplicialObject.Augmented C)
    (hP : ∀ n : ℕ, Injective (P.right.obj (SimplexCategory.mk n)))
    (ed : NormalizedCoaugmentation.MappedExtraCodegeneracy F P) :
    (normalizedInjectiveResolution F P hP ed).ι =
      NormalizedCoaugmentation.coaugmentation P := rfl

end CategoryTheory.CosimplicialObject.Augmented

end
