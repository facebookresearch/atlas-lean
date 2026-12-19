/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.PrimitiveExtensionObstruction
public import Mathlib.CategoryTheory.Comma.Over.Pullback

/-!
# Primitive-extension sequences as a functor of the prescribed cycle

The domain is the native over category of cycle maps. Its objects retain the variable
base parameter, and its arrows are actual commuting triangles. Native pullback
functoriality, transported through the canonical pullback symmetry, gives exactly the
original primitive objects. The transition and obstruction form one short-complex
functor; no new category of choices or expected comparison is introduced.

Vanishing of the actual kernel homology earns epimorphic extension. Acyclicity is one
sufficient condition. Vanishing of kernel cycles also gives uniqueness. These are
finite extension criteria and do not assert an infinite compatible family.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace CochainComplex.PrimitiveExtension

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Native pullback functoriality on the original, ordered primitive pullback objects. -/
def primitiveObjectFunctor (K : CochainComplex C ℤ) (n : ℤ) :
    Over (K.cycles (n + 1)) ⥤ C where
  obj Y := primitiveObject K n Y.hom
  map {Y Y'} b := (pullbackSymmetry (K.toCycles n (n + 1)) Y.hom).hom ≫
    (Over.forget (K.X n)).map ((Over.pullback (K.toCycles n (n + 1))).map b) ≫
      (pullbackSymmetry (K.toCycles n (n + 1)) Y'.hom).inv
  map_id Y := by simp
  map_comp b c := by simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]

@[reassoc (attr := simp)]
theorem primitiveObjectFunctor_map_vector (K : CochainComplex C ℤ) (n : ℤ)
    {Y Y' : Over (K.cycles (n + 1))} (b : Y ⟶ Y') :
    (primitiveObjectFunctor K n).map b ≫ primitiveVector K n Y'.hom =
      primitiveVector K n Y.hom := by
  simp [primitiveObjectFunctor, primitiveVector, Over.pullback, Category.assoc]

@[reassoc (attr := simp)]
theorem primitiveObjectFunctor_map_base (K : CochainComplex C ℤ) (n : ℤ)
    {Y Y' : Over (K.cycles (n + 1))} (b : Y ⟶ Y') :
    (primitiveObjectFunctor K n).map b ≫ primitiveBase K n Y'.hom =
      primitiveBase K n Y.hom ≫ b.left := by
  simp [primitiveObjectFunctor, primitiveBase, Over.pullback, Category.assoc]

/-- The native pullback map equals the previously constructed original primitive map. -/
theorem primitiveObjectFunctor_map_eq (K : CochainComplex C ℤ) (n : ℤ)
    {Y Y' : Over (K.cycles (n + 1))} (b : Y ⟶ Y') :
    (primitiveObjectFunctor K n).map b = primitiveMap (𝟙 K) n Y.hom Y'.hom b.left
      (by simpa only [cyclesMap_id, Category.comp_id] using (Over.w b).symm) := by
  apply pullback.hom_ext
  · simp only [primitiveObjectFunctor_map_vector, primitiveMap_vector,
      HomologicalComplex.id_f, Category.comp_id]
  · simp only [primitiveObjectFunctor_map_base, primitiveMap_base]

variable (S : ShortComplex (CochainComplex C ℤ)) (hS : S.ShortExact) (n : ℤ)

def quotientPrimitiveFunctor : Over (S.X₂.cycles (n + 1)) ⥤ C :=
  Over.map (cyclesMap S.g (n + 1)) ⋙ primitiveObjectFunctor S.X₃ n

def primitiveSequence (Y : Over (S.X₂.cycles (n + 1))) : ShortComplex C :=
  ShortComplex.mk (transition S.g n Y.hom) (obstruction S hS n Y.hom)
    (transition_obstruction S hS n Y.hom)

/-- The right-hand native pullback map is the actual quotient component of the coefficient
diagram naturality theorem, specialized to the identity on the short exact sequence. -/
theorem quotientPrimitiveFunctor_map_eq {Y Y' : Over (S.X₂.cycles (n + 1))}
    (b : Y ⟶ Y') :
    (quotientPrimitiveFunctor S n).map b =
      quotientPrimitiveMap S n Y.hom (𝟙 S) Y'.hom b.left
        (by simpa only [ShortComplex.id_τ₂, cyclesMap_id, Category.comp_id]
          using (Over.w b).symm) := by
  simpa only [quotientPrimitiveFunctor, Functor.comp_map, Over.map_obj_hom,
    Over.map_map_left, quotientPrimitiveMap, ShortComplex.id_τ₃] using
      primitiveObjectFunctor_map_eq S.X₃ n ((Over.map (cyclesMap S.g (n + 1))).map b)

/-- The entire original extension short complex maps along a prescribed-cycle triangle. -/
def primitiveSequenceMap {Y Y' : Over (S.X₂.cycles (n + 1))} (b : Y ⟶ Y') :
    primitiveSequence S hS n Y ⟶ primitiveSequence S hS n Y' where
  τ₁ := (primitiveObjectFunctor S.X₂ n).map b
  τ₂ := (quotientPrimitiveFunctor S n).map b
  τ₃ := 𝟙 _
  comm₁₂ := by
    apply pullback.hom_ext
    · simp [primitiveSequence, quotientPrimitiveFunctor, Category.assoc]
    · simp [primitiveSequence, quotientPrimitiveFunctor, Category.assoc]
  comm₂₃ := by
    have h := obstruction_naturality S hS n Y.hom (𝟙 S) Y'.hom b.left
      (by simpa only [ShortComplex.id_τ₂, cyclesMap_id, Category.comp_id]
        using (Over.w b).symm) hS
    simpa only [primitiveSequence, Category.comp_id, quotientPrimitiveFunctor_map_eq,
      ShortComplex.id_τ₁, homologyMap_id] using h

/-- One functor retains the original primitive transition, obstruction and coefficient maps. -/
def primitiveSequenceFunctor : Over (S.X₂.cycles (n + 1)) ⥤ ShortComplex C where
  obj := primitiveSequence S hS n
  map := primitiveSequenceMap S hS n
  map_id Y := by
    apply ShortComplex.hom_ext
    all_goals simp only [primitiveSequenceMap, Functor.map_id,
      ShortComplex.id_τ₁, ShortComplex.id_τ₂, ShortComplex.id_τ₃]
  map_comp b c := by
    apply ShortComplex.hom_ext
    all_goals simp only [primitiveSequenceMap, Functor.map_comp,
      ShortComplex.comp_τ₁, ShortComplex.comp_τ₂, ShortComplex.comp_τ₃, Category.id_comp]

theorem primitiveSequenceFunctor_obj_exact (Y : Over (S.X₂.cycles (n + 1))) :
    ((primitiveSequenceFunctor S hS n).obj Y).Exact :=
  primitive_transition_exact S hS n Y.hom

/-- A vanishing actual obstruction target earns extension of all finite primitives. -/
theorem transition_epi_of_isZero_kernel_homology {U : C}
    (y : U ⟶ S.X₂.cycles (n + 1)) (h : IsZero (S.X₁.homology (n + 1))) :
    Epi (transition S.g n y) :=
  (transition_epi_iff_obstruction_zero S hS n y).2 (h.eq_of_tgt _ _)

/-- Native acyclicity of the kernel complex is sufficient for epimorphic extension. -/
theorem transition_epi_of_acyclic_kernel {U : C}
    (y : U ⟶ S.X₂.cycles (n + 1)) (h : S.X₁.Acyclic) :
    Epi (transition S.g n y) :=
  transition_epi_of_isZero_kernel_homology S hS n y ((h (n + 1)).isZero_homology)

/-- Vanishing actual kernel cycles gives uniqueness of a finite primitive extension. -/
theorem transition_mono_of_isZero_kernel_cycles {U : C}
    (y : U ⟶ S.X₂.cycles (n + 1)) (h : IsZero (S.X₁.cycles n)) :
    Mono (transition S.g n y) := by
  let T := ShortComplex.mk (kernelCycleInclusion S n y) (transition S.g n y)
    (kernelCycleInclusion_transition S n y)
  exact (T.exact_iff_mono (h.eq_of_src _ _)).1 (kernelCycleInclusion_exact S hS n y)

/-- The original extension is an isomorphism when both its actual ambiguity and obstruction
objects vanish. No isomorphism or epi input is required. -/
theorem transition_isIso_of_kernel_cycles_and_homology_zero {U : C}
    (y : U ⟶ S.X₂.cycles (n + 1)) (hc : IsZero (S.X₁.cycles n))
    (hh : IsZero (S.X₁.homology (n + 1))) : IsIso (transition S.g n y) := by
  haveI : Mono (transition S.g n y) := transition_mono_of_isZero_kernel_cycles S hS n y hc
  haveI : Epi (transition S.g n y) := transition_epi_of_isZero_kernel_homology S hS n y hh
  exact isIso_of_mono_of_epi _

end CochainComplex.PrimitiveExtension
