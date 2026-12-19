/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.CyclesAdjunction
public import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-!
# Native cycles of a chosen limit of complexes

**Mathematical context.**
The ambient categories carry the native zero morphisms and homology objects required by the
displayed functors. Complex shapes and degrees are arbitrary, including self-loops. Singles use
a native zero object; cycles are outgoing kernels and opcycles are incoming cokernels.

The local preservation assumptions in the statements apply only to their actual chosen kernel,
cokernel, limit or colimit diagrams; no ambient completeness is required.

**Source:** Derived here from Mathlib’s native constructors and universal properties.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

universe u v w a b

variable (C : Type u) [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
  [CategoryWithHomology C]
variable {ι : Type w} [DecidableEq ι] (c : ComplexShape ι) (i : ι)
variable {J : Type a} [Category.{b} J]

private lemma cyclesPreservesLimit (F : J ⥤ HomologicalComplex C c) :
    PreservesLimit F (cyclesFunctor C c i) :=
  (singleCyclesAdjunction C c i).rightAdjoint_preservesLimits.preservesLimitsOfShape.preservesLimit

/-- **Native cycles of a chosen complex limit are the earned limit of its original cycles.**
Let C have zero morphisms, a zero object and native homology; c is any shape. F:J⥤HC(C,c) has a
chosen limit. Z_i is the outgoing kernel; its target limit is earned from the adjunction.
Native cycles of a chosen complex limit are the earned limit of its original cycles.
\[ Z_i(\operatorname{lim}F)\cong\operatorname{lim}(Z_iF) \]
**Source:** Derived here using native preserved-limit or colimit comparisons.
-/
def cyclesLimitIso (F : J ⥤ HomologicalComplex C c) [HasLimit F] :
    letI : PreservesLimit F (cyclesFunctor C c i) := cyclesPreservesLimit C c i F
    (limit F).cycles i ≅ limit (F ⋙ cyclesFunctor C c i) := by
  letI : PreservesLimit F (cyclesFunctor C c i) := cyclesPreservesLimit C c i F
  exact preservesLimitIso (cyclesFunctor C c i) F

/-- **The actual forward comparison retains the native cycle map of each original projection.**
Let C have zero morphisms, a zero object and native homology; c is any shape. F:J⥤HC(C,c) has a
chosen limit. Z_i is the outgoing kernel; its target limit is earned from the adjunction.
The actual forward comparison retains the native cycle map of each original projection.
\[ Z_i(\operatorname{lim}F)\cong\operatorname{lim}(Z_iF) \]
**Source:** Derived here using native preserved-limit or colimit comparisons.
-/
lemma cyclesLimitIso_hom_π (F : J ⥤ HomologicalComplex C c) [HasLimit F] (j : J) :
    letI : PreservesLimit F (cyclesFunctor C c i) := cyclesPreservesLimit C c i F
    (cyclesLimitIso C c i F).hom ≫ limit.π (F ⋙ cyclesFunctor C c i) j =
      cyclesMap (limit.π F j) i := by
  letI : PreservesLimit F (cyclesFunctor C c i) := cyclesPreservesLimit C c i F
  exact preservesLimitIso_hom_π (cyclesFunctor C c i) F j

/-- **The forward comparison commutes with the actual inclusions into the original terms.**
Let C have zero morphisms, a zero object and native homology; c is any shape. F:J⥤HC(C,c) has a
chosen limit. Z_i is the outgoing kernel; its target limit is earned from the adjunction.
The forward comparison commutes with the actual inclusions into the original terms.
\[ Z_i(\operatorname{lim}F)\cong\operatorname{lim}(Z_iF) \]
**Source:** Derived here using native preserved-limit or colimit comparisons.
-/
lemma cyclesLimitIso_hom_π_iCycles (F : J ⥤ HomologicalComplex C c) [HasLimit F] (j : J) :
    letI : PreservesLimit F (cyclesFunctor C c i) := cyclesPreservesLimit C c i F
    (cyclesLimitIso C c i F).hom ≫ limit.π (F ⋙ cyclesFunctor C c i) j ≫
        (F.obj j).iCycles i =
      (limit F).iCycles i ≫ (limit.π F j).f i := by
  letI : PreservesLimit F (cyclesFunctor C c i) := cyclesPreservesLimit C c i F
  change (preservesLimitIso (cyclesFunctor C c i) F).hom ≫
    limit.π (F ⋙ cyclesFunctor C c i) j ≫ (F.obj j).iCycles i = _
  rw [preservesLimitIso_hom_π_assoc, cyclesMap_i]

/-- **The inverse comparison has the same original projection on every native cycle object.**
Let C have zero morphisms, a zero object and native homology; c is any shape. F:J⥤HC(C,c) has a
chosen limit. Z_i is the outgoing kernel; its target limit is earned from the adjunction.
The inverse comparison has the same original projection on every native cycle object.
\[ Z_i(\operatorname{lim}F)\cong\operatorname{lim}(Z_iF) \]
**Source:** Derived here using native preserved-limit or colimit comparisons.
-/
lemma cyclesLimitIso_inv_π (F : J ⥤ HomologicalComplex C c) [HasLimit F] (j : J) :
    letI : PreservesLimit F (cyclesFunctor C c i) := cyclesPreservesLimit C c i F
    (cyclesLimitIso C c i F).inv ≫ cyclesMap (limit.π F j) i =
      limit.π (F ⋙ cyclesFunctor C c i) j := by
  letI : PreservesLimit F (cyclesFunctor C c i) := cyclesPreservesLimit C c i F
  exact preservesLimitIso_inv_π (cyclesFunctor C c i) F j

/-- **Comparison is natural for the actual map between two individually chosen complex limits.**
Let C have zero morphisms, a zero object and native homology; c is any shape. F:J⥤HC(C,c) has a
chosen limit. Z_i is the outgoing kernel; its target limit is earned from the adjunction.
Comparison is natural for the actual map between two individually chosen complex limits.
\[ Z_i(\operatorname{lim}F)\cong\operatorname{lim}(Z_iF) \]
**Source:** Derived here using native preserved-limit or colimit comparisons.
-/
lemma cyclesLimitIso_naturality (F G : J ⥤ HomologicalComplex C c)
    [HasLimit F] [HasLimit G] (α : F ⟶ G) :
    letI : PreservesLimit F (cyclesFunctor C c i) := cyclesPreservesLimit C c i F
    letI : PreservesLimit G (cyclesFunctor C c i) := cyclesPreservesLimit C c i G
    cyclesMap (limMap α) i ≫ (cyclesLimitIso C c i G).hom =
      (cyclesLimitIso C c i F).hom ≫
        limMap (Functor.whiskerRight α (cyclesFunctor C c i)) := by
  letI : PreservesLimit F (cyclesFunctor C c i) := cyclesPreservesLimit C c i F
  letI : PreservesLimit G (cyclesFunctor C c i) := cyclesPreservesLimit C c i G
  apply limit.hom_ext
  intro j
  change ((cyclesFunctor C c i).map (limMap α) ≫
      (preservesLimitIso (cyclesFunctor C c i) G).hom) ≫
      limit.π (G ⋙ cyclesFunctor C c i) j =
    ((preservesLimitIso (cyclesFunctor C c i) F).hom ≫
      limMap (Functor.whiskerRight α (cyclesFunctor C c i))) ≫
      limit.π (G ⋙ cyclesFunctor C c i) j
  simp only [Category.assoc, preservesLimitIso_hom_π, limMap_π,
    Functor.whiskerRight_app, preservesLimitIso_hom_π_assoc, ← Functor.map_comp]

end HomologicalComplex
