/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.GlueData
public import Mathlib.CategoryTheory.EffectiveEpi.Basic
public import Mathlib.CategoryTheory.Sites.Canonical
public import Mathlib.CategoryTheory.Sites.Sheafification

import MathlibExt.CategoryTheory.GlueData.Basic
import MathlibExt.CategoryTheory.Limits.Shapes.Multicoequalizer
import MathlibExt.CategoryTheory.Sites.CanonicalSheafCover

/-!
# Effective canonical chart covers

For `D : GlueData (Sheaf J A)` on any site, the chart maps of any selected gluing
multicoequalizer form an effective epimorphic family, with no restriction on the category
of values `A` and no sheafification or subcanonicity hypothesis. This is a specialization
of the result for every multicoequalizer in every category.

For a subcanonical site `J` on `C : Type u` with `[Category.{v} C]` and
`[HasSheafify J (Type (max u v w))]`, the chart family also covers the selected gluing
for the canonical topology on the category of sheaves.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.GlueData

open Limits

universe w v u a b

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- On any site `J` on a category `C`, for any category of values `A`,
`D : GlueData (Sheaf J A)` and `[HasMulticoequalizer D.diagram]`, the chart maps
`D.ι i : D.U i ⟶ D.glued` form an effective epimorphic family. No sheafification,
subcanonicity, coproduct or nonempty index hypothesis is required. -/
theorem sheaf_ι_effectiveEpiFamily {A : Type a} [Category.{b} A]
    (D : GlueData (Sheaf J A)) [HasMulticoequalizer D.diagram] : EffectiveEpiFamily D.U D.ι :=
  inferInstanceAs (EffectiveEpiFamily D.diagram.right (Limits.Multicoequalizer.π D.diagram))

variable [J.Subcanonical] [HasSheafify J (Type (max u v w))]
  (D : GlueData (Sheaf J (Type (max u v w)))) [HasMulticoequalizer D.diagram]

/-- For `D : GlueData (Sheaf J (Type (max u v w)))` on a subcanonical site `J` on
`C : Type u` with `[Category.{v} C]`, `[HasSheafify J (Type (max u v w))]` and a selected
`[HasMulticoequalizer D.diagram]`, `Sieve.ofArrows D.U D.ι` covers `D.glued` for
`Sheaf.canonicalTopology (Sheaf J (Type (max u v w)))`. Empty chart families are allowed. -/
theorem sheaf_ι_canonicalCover :
    Sieve.ofArrows D.U D.ι ∈ Sheaf.canonicalTopology (Sheaf J (Type (max u v w))) D.glued :=
  GrothendieckTopology.canonicalCover_of_uliftYoneda_locally_factors
    J D.U D.glued D.ι
      (GrothendieckTopology.uliftYoneda_locally_factors_of_epi_sigmaDesc J D.U D.glued D.ι)

end CategoryTheory.GlueData
