/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.CyclesLimit
public import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-!
# Limit preservation by the cycles functor

In a category with zero morphisms and homology, cycles preserve limits of
any shape whose limits exist in the underlying category. Evaluations of
a complex limit cone are limiting. The original cycle-cone construction
therefore supplies the preservation instance for every diagram.

The native preserved-limit comparison is the same isomorphism as the
original cycle-cone comparison: both retain every complex projection.
Their equality follows by joint monicity of the limit projections. No
limit preservation by homology, compatible family or comparison
isomorphism is an assumption.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v uI uJ vJ

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  [CategoryWithHomology C] {I : Type uI} {c : ComplexShape I}
  {J : Type uJ} [Category.{vJ} J] [HasLimitsOfShape J C]

/-- The original degreewise limit-cone theorem supplies limit preservation
for cycles at a fixed complex degree, without homology-limit preservation. -/
instance cyclesFunctor_preservesLimitsOfShape (i : I) :
    PreservesLimitsOfShape J (cyclesFunctor C c i) where
  preservesLimit {F} :=
    { preserves {s} hs :=
        ⟨cyclesMapConeIsLimitOfEval s
          (fun k => isLimitOfPreserves (eval C c k) hs) i⟩ }

/-- The native preserved-limit isomorphism agrees with the original
cycle-cone isomorphism on the same limiting complex and projections. -/
theorem cyclesFunctor_preservesLimitIso_eq_cycleConeLimitIso
    (F : J ⥤ HomologicalComplex C c) (i : I) :
    preservesLimitIso (cyclesFunctor C c i) F =
      cycleConeLimitIso (limit.cone F)
        (fun k => isLimitOfPreserves (eval C c k) (limit.isLimit F)) i := by
  apply Iso.ext
  apply limit.hom_ext
  intro j
  simp only [preservesLimitIso_hom_π, cycleConeLimitIso_π, cyclesFunctor_map]

end HomologicalComplex
