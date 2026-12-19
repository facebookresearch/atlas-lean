/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.OpcyclesAdjunction
public import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-!
# Native incoming cokernels of a chosen colimit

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

private lemma opcyclesPreservesColimit (F : J ⥤ HomologicalComplex C c) :
    PreservesColimit F (opcyclesFunctor C c i) :=
  (opcyclesSingleAdjunction C c
    i).leftAdjoint_preservesColimits.preservesColimitsOfShape.preservesColimit

/-- **Actual incoming cokernels of the chosen complex colimit give the earned target colimit.**
Let C have zero morphisms, a zero object and native homology; c is any shape. F:J⥤HC(C,c) has a
chosen colimit. Q_i is the incoming cokernel; its target colimit is earned from the adjunction.
Actual incoming cokernels of the chosen complex colimit give the earned target colimit.
\[ Q_i(\operatorname{colim}F)\cong\operatorname{colim}(Q_iF) \]
**Source:** Derived here using native preserved-limit or colimit comparisons.
-/
def opcyclesColimitIso (F : J ⥤ HomologicalComplex C c) [HasColimit F] :
    letI : PreservesColimit F (opcyclesFunctor C c i) := opcyclesPreservesColimit C c i F
    (colimit F).opcycles i ≅ colimit (F ⋙ opcyclesFunctor C c i) := by
  letI : PreservesColimit F (opcyclesFunctor C c i) := opcyclesPreservesColimit C c i F
  exact preservesColimitIso (opcyclesFunctor C c i) F

/-- **The forward comparison retains the native opcycles map of every original inclusion.**
Let C have zero morphisms, a zero object and native homology; c is any shape. F:J⥤HC(C,c) has a
chosen colimit. Q_i is the incoming cokernel; its target colimit is earned from the adjunction.
The forward comparison retains the native opcycles map of every original inclusion.
\[ Q_i(\operatorname{colim}F)\cong\operatorname{colim}(Q_iF) \]
**Source:** Derived here using native preserved-limit or colimit comparisons.
-/
lemma opcyclesColimitIso_ι_hom (F : J ⥤ HomologicalComplex C c) [HasColimit F] (j : J) :
    letI : PreservesColimit F (opcyclesFunctor C c i) := opcyclesPreservesColimit C c i F
    opcyclesMap (colimit.ι F j) i ≫ (opcyclesColimitIso C c i F).hom =
      colimit.ι (F ⋙ opcyclesFunctor C c i) j := by
  letI : PreservesColimit F (opcyclesFunctor C c i) := opcyclesPreservesColimit C c i F
  exact ι_preservesColimitIso_hom (opcyclesFunctor C c i) F j

/-- **The inverse comparison is the original colimit inclusion on every incoming quotient.**
Let C have zero morphisms, a zero object and native homology; c is any shape. F:J⥤HC(C,c) has a
chosen colimit. Q_i is the incoming cokernel; its target colimit is earned from the adjunction.
The inverse comparison is the original colimit inclusion on every incoming quotient.
\[ Q_i(\operatorname{colim}F)\cong\operatorname{colim}(Q_iF) \]
**Source:** Derived here using native preserved-limit or colimit comparisons.
-/
lemma opcyclesColimitIso_ι_inv (F : J ⥤ HomologicalComplex C c) [HasColimit F] (j : J) :
    letI : PreservesColimit F (opcyclesFunctor C c i) := opcyclesPreservesColimit C c i F
    colimit.ι (F ⋙ opcyclesFunctor C c i) j ≫ (opcyclesColimitIso C c i F).inv =
      opcyclesMap (colimit.ι F j) i := by
  letI : PreservesColimit F (opcyclesFunctor C c i) := opcyclesPreservesColimit C c i F
  exact ι_preservesColimitIso_inv (opcyclesFunctor C c i) F j

/-- **The actual inverse comparison commutes with the native incoming projections.**
Let C have zero morphisms, a zero object and native homology; c is any shape. F:J⥤HC(C,c) has a
chosen colimit. Q_i is the incoming cokernel; its target colimit is earned from the adjunction.
The actual inverse comparison commutes with the native incoming projections.
\[ Q_i(\operatorname{colim}F)\cong\operatorname{colim}(Q_iF) \]
**Source:** Derived here using native preserved-limit or colimit comparisons.
-/
lemma pOpcycles_opcyclesColimitIso_ι_inv (F : J ⥤ HomologicalComplex C c)
    [HasColimit F] (j : J) :
    letI : PreservesColimit F (opcyclesFunctor C c i) := opcyclesPreservesColimit C c i F
    (F.obj j).pOpcycles i ≫ colimit.ι (F ⋙ opcyclesFunctor C c i) j ≫
        (opcyclesColimitIso C c i F).inv =
      (colimit.ι F j).f i ≫ (colimit F).pOpcycles i := by
  letI : PreservesColimit F (opcyclesFunctor C c i) := opcyclesPreservesColimit C c i F
  rw [opcyclesColimitIso_ι_inv, p_opcyclesMap]

end HomologicalComplex
