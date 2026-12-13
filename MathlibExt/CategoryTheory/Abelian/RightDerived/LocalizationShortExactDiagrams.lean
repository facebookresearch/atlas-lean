/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.LocalizationShortExactNaturality
public import MathlibExt.CategoryTheory.Abelian.FaithfulShortExactTransport
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Limits.HasExactLimitsOfShape

/-!
# Short exact diagrams of the original derived localization unit

The existing kernel/coimage and image/cokernel sequences of the original
ordinary derived localization unit are functorial in additive coefficients.
They therefore give short exact diagrams over any coefficient indexing category,
with the original degree and original derived coefficient maps.

The native short-complex functor equivalence assembles a diagram of actual
short exact sequences into a short exact sequence in the functor category.
Its computed evaluation isomorphism retains each original component sequence
and conjugates the native derived connecting map by those same endpoint maps.

Limits preserve exactness at the middle and the monic first map. Full short
exactness after limits requires the separate native exact-limits hypothesis.
There is no identification of a derived functor of a limit with a limit of
derived objects, or faithfulness/exactness assumption on the reflector/inclusion.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uJ vJ uC vC uE vE uD vD uA vA

namespace CategoryTheory.ShortComplex.ShortExactSequences

variable {J : Type uJ} [Category.{vJ} J]
  {E : Type uE} [Category.{vE} E] [Abelian E]

private theorem inverseDiagram_shortExact (S : J ⥤ ShortExactSequences E) :
    ((ShortComplex.functorEquivalence J E).inverse.obj
      (S ⋙ (ShortComplex.isShortExact E).ι)).ShortExact := by
  let U := (ShortComplex.functorEquivalence J E).inverse.obj
    (S ⋙ (ShortComplex.isShortExact E).ι)
  have hj (j : J) : (U.map ((evaluation J E).obj j)).ShortExact :=
    (ShortComplex.shortExact_iff_of_iso
      (((ShortComplex.functorEquivalence J E).counitIso.app
        (S ⋙ (ShortComplex.isShortExact E).ι)).app j)).mpr (S.obj j).property
  apply ShortComplex.ShortExact.mk'
  · apply U.exact_iff_isZero_homology.mpr
    apply (IsZero.iff_id_eq_zero U.homology).mpr
    apply NatTrans.ext
    funext j
    change 𝟙 (U.homology.obj j) = 0
    have hz : IsZero (U.homology.obj j) :=
      (U.mapHomologyIso ((evaluation J E).obj j)).isZero_iff.mp
        ((U.map ((evaluation J E).obj j)).exact_iff_isZero_homology.mp (hj j).exact)
    exact (IsZero.iff_id_eq_zero _).mp hz
  · exact (NatTrans.mono_iff_mono_app U.f).mpr (fun j => (hj j).mono_f)
  · exact (NatTrans.epi_iff_epi_app U.g).mpr (fun j => (hj j).epi_g)

/-- Assemble actual short exact component sequences through the native
short-complex functor equivalence; all diagram morphisms are retained. -/
def diagramFunctor : (J ⥤ ShortExactSequences E) ⥤ ShortExactSequences (J ⥤ E) := by
  let F := (whiskeringRight J (ShortExactSequences E) (ShortComplex E)).obj
      (ShortComplex.isShortExact E).ι ⋙ (ShortComplex.functorEquivalence J E).inverse
  exact ShortComplex.familyFunctor F (fun S => by exact inverseDiagram_shortExact S)

/-- Evaluation of an actual short exact sequence of diagrams is native exact evaluation. -/
def evaluationFunctor (j : J) : ShortExactSequences (J ⥤ E) ⥤ ShortExactSequences E :=
  ShortComplex.mapFunctor ((evaluation J E).obj j)
    (fun U hU => hU.map_of_exact ((evaluation J E).obj j))

/-- The native counit compares the evaluated assembled sequence to the same
original component sequence, with its actual three endpoint maps. -/
def diagramEvaluationIso (S : J ⥤ ShortExactSequences E) (j : J) :
    (evaluationFunctor j).obj (diagramFunctor.obj S) ≅ S.obj j :=
  ObjectProperty.isoMk
    (((ShortComplex.functorEquivalence J E).counitIso.app
      (S ⋙ (ShortComplex.isShortExact E).ι)).app j)

/-- The same original component connecting map is the conjugate of the
connecting map of the evaluated assembled sequence, at q and q+1. -/
theorem rightDerivedConnecting_evaluation [HasInjectiveResolutions E]
    {A : Type uA} [Category.{vA} A] [Abelian A]
    (T : E ⥤ A) [T.Additive] (S : J ⥤ ShortExactSequences E) (j : J) (q : ℕ) :
    (whiskerLeft S (Functor.rightDerivedConnecting T q)).app j =
      (T.rightDerived q).map (diagramEvaluationIso S j).inv.hom.τ₃ ≫
        (Functor.rightDerivedConnecting T q).app
          ((evaluationFunctor j).obj (diagramFunctor.obj S)) ≫
        (T.rightDerived (q + 1)).map (diagramEvaluationIso S j).hom.hom.τ₁ :=
  ShortComplex.rightDerivedConnecting_conjugate T (diagramEvaluationIso S j) q

section Limits

variable [HasLimitsOfShape J E]

private theorem limit_additive : (lim : (J ⥤ E) ⥤ E).Additive :=
  preservesFiniteLimits_le_additiveFunctor (J ⥤ E) E
    (lim : (J ⥤ E) ⥤ E) (by
      change PreservesFiniteLimits (lim : (J ⥤ E) ⥤ E)
      infer_instance)

/-- The original short complex obtained by taking limits; exactness at its
last object is deliberately not part of this construction. -/
def leftExactLimit (S : ShortExactSequences (J ⥤ E)) : ShortComplex E := by
  letI : (lim : (J ⥤ E) ⥤ E).Additive := by exact limit_additive
  exact S.obj.map (lim : (J ⥤ E) ⥤ E)

/-- Native left exactness of limits retains the monic first map and exact
middle of every actual short exact diagram. -/
theorem leftExactLimit_exact_and_mono (S : ShortExactSequences (J ⥤ E)) :
    (leftExactLimit S).Exact ∧ Mono (leftExactLimit S).f := by
  letI : (lim : (J ⥤ E) ⥤ E).Additive := by exact limit_additive
  exact (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono
    (lim : (J ⥤ E) ⥤ E)).mp inferInstance S.obj S.property

/-- Full short exactness after limits uses the genuine native exact-J-limits
hypothesis, rather than a chosen epimorphism or desired output isomorphism. -/
def limitFunctor [HasExactLimitsOfShape J E] :
    ShortExactSequences (J ⥤ E) ⥤ ShortExactSequences E := by
  letI : (lim : (J ⥤ E) ⥤ E).Additive := by exact limit_additive
  exact ShortComplex.mapFunctor (lim : (J ⥤ E) ⥤ E)
    (fun U hU => hU.map_of_exact (lim : (J ⥤ E) ⥤ E))

end Limits

end CategoryTheory.ShortComplex.ShortExactSequences

namespace CategoryTheory.Adjunction

variable {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {L : E ⥤ D} {R : D ⥤ E} [L.Additive] [R.Additive] (adj : L ⊣ R)

include adj

/-- The existing kernel/coimage sequence and its original derived coefficient
map form a functor on the native category of additive coefficients. -/
def rightDerivedLocalizationKernelSequenceFunctor (n : ℕ) (X : C) :
    (C ⥤+ E) ⥤ ShortComplex.ShortExactSequences E where
  obj F := adj.rightDerivedLocalizationKernelSequence F.obj n X
  map α := adj.rightDerivedLocalizationKernelSequenceMap _ _ α.hom n X
  map_id F := by
    apply ObjectProperty.hom_ext
    apply ShortComplex.hom_ext
    · apply equalizer.hom_ext
      simp [rightDerivedLocalizationKernelSequenceMap, rightDerivedLocalizationKernelMap,
        kernel.map]
    · simp [rightDerivedLocalizationKernelSequenceMap]
    · apply coequalizer.hom_ext
      simp [rightDerivedLocalizationKernelSequenceMap, rightDerivedLocalizationCoimageMap,
        cokernel.map]
  map_comp α β := by
    apply ObjectProperty.hom_ext
    apply ShortComplex.hom_ext
    · apply equalizer.hom_ext
      simp [rightDerivedLocalizationKernelSequenceMap, rightDerivedLocalizationKernelMap,
        kernel.map, Category.assoc]
    · simp [rightDerivedLocalizationKernelSequenceMap]
    · apply coequalizer.hom_ext
      simp [rightDerivedLocalizationKernelSequenceMap, rightDerivedLocalizationCoimageMap,
        cokernel.map, Category.assoc]

/-- The existing image/cokernel sequence and its original derived target map
form the corresponding functor on additive coefficients. -/
def rightDerivedLocalizationCokernelSequenceFunctor (n : ℕ) (X : C) :
    (C ⥤+ E) ⥤ ShortComplex.ShortExactSequences E where
  obj F := adj.rightDerivedLocalizationCokernelSequence F.obj n X
  map α := adj.rightDerivedLocalizationCokernelSequenceMap _ _ α.hom n X
  map_id F := by
    apply ObjectProperty.hom_ext
    apply ShortComplex.hom_ext
    · apply equalizer.hom_ext
      simp [rightDerivedLocalizationCokernelSequenceMap, rightDerivedLocalizationImageMap,
        kernel.map]
    · simp [rightDerivedLocalizationCokernelSequenceMap]
    · apply coequalizer.hom_ext
      simp [rightDerivedLocalizationCokernelSequenceMap, rightDerivedLocalizationCokernelMap,
        cokernel.map]
  map_comp α β := by
    apply ObjectProperty.hom_ext
    apply ShortComplex.hom_ext
    · apply equalizer.hom_ext
      simp [rightDerivedLocalizationCokernelSequenceMap, rightDerivedLocalizationImageMap,
        kernel.map, Category.assoc]
    · simp [rightDerivedLocalizationCokernelSequenceMap]
    · apply coequalizer.hom_ext
      simp [rightDerivedLocalizationCokernelSequenceMap, rightDerivedLocalizationCokernelMap,
        cokernel.map, Category.assoc]

/-- The actual kernel/coimage short exact diagram of a coefficient diagram.
Its component at j is the original n-th derived localization-unit sequence. -/
def rightDerivedLocalizationKernelDiagram (Φ : J ⥤ (C ⥤ E))
    [∀ j, (Φ.obj j).Additive] (n : ℕ) (X : C) :
    J ⥤ ShortComplex.ShortExactSequences E :=
  (additiveFunctor C E).lift Φ (fun j => by
    change (Φ.obj j).Additive
    infer_instance) ⋙
    adj.rightDerivedLocalizationKernelSequenceFunctor n X

/-- The same coefficient diagram gives the original image/cokernel short exact
diagram, with the actual native coefficient maps at every arrow. -/
def rightDerivedLocalizationCokernelDiagram (Φ : J ⥤ (C ⥤ E))
    [∀ j, (Φ.obj j).Additive] (n : ℕ) (X : C) :
    J ⥤ ShortComplex.ShortExactSequences E :=
  (additiveFunctor C E).lift Φ (fun j => by
    change (Φ.obj j).Additive
    infer_instance) ⋙
    adj.rightDerivedLocalizationCokernelSequenceFunctor n X

section Connecting

variable [HasInjectiveResolutions E] {A : Type uA} [Category.{vA} A] [Abelian A]
  (T : E ⥤ A) [T.Additive]

/-- The native connecting transformation on the original kernel/coimage
coefficient diagram, at its original unit degree n and boundary degree q. -/
def rightDerivedLocalizationKernelConnectingDiagram (Φ : J ⥤ (C ⥤ E))
    [∀ j, (Φ.obj j).Additive] (n q : ℕ) (X : C) :
    adj.rightDerivedLocalizationKernelDiagram Φ n X ⋙ (ShortComplex.isShortExact E).ι ⋙
        ShortComplex.π₃ ⋙ T.rightDerived q ⟶
      adj.rightDerivedLocalizationKernelDiagram Φ n X ⋙ (ShortComplex.isShortExact E).ι ⋙
        ShortComplex.π₁ ⋙ T.rightDerived (q + 1) :=
  whiskerLeft (adj.rightDerivedLocalizationKernelDiagram Φ n X)
    (Functor.rightDerivedConnecting T q)

/-- The analogous native connecting transformation on the original
image/cokernel diagram retains the same coefficient arrows and q/q+1 indices. -/
def rightDerivedLocalizationCokernelConnectingDiagram (Φ : J ⥤ (C ⥤ E))
    [∀ j, (Φ.obj j).Additive] (n q : ℕ) (X : C) :
    adj.rightDerivedLocalizationCokernelDiagram Φ n X ⋙ (ShortComplex.isShortExact E).ι ⋙
        ShortComplex.π₃ ⋙ T.rightDerived q ⟶
      adj.rightDerivedLocalizationCokernelDiagram Φ n X ⋙ (ShortComplex.isShortExact E).ι ⋙
        ShortComplex.π₁ ⋙ T.rightDerived (q + 1) :=
  whiskerLeft (adj.rightDerivedLocalizationCokernelDiagram Φ n X)
    (Functor.rightDerivedConnecting T q)

end Connecting

end CategoryTheory.Adjunction
