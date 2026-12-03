/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.EffectiveEpi.Basic
public import Mathlib.CategoryTheory.Sites.Canonical
public import MathlibExt.CategoryTheory.GlueData.Sheaf

import MathlibExt.CategoryTheory.GlueData.Basic
import MathlibExt.CategoryTheory.Sites.CanonicalSheafCover

/-!
# Effective canonical chart covers

For a subcanonical site `J` on `C : Type u` with `[Category.{v} C]` and
`[HasSheafify J (Type (max u v w))]`, the chart maps of ordinary monic sheaf gluing data
form an effective epimorphic family and cover any selected gluing multicoequalizer for the
canonical sheaf topology.
An effective family indexed by a type small in the same value universe remains effective
along any supplied family of pullback squares. Its index universe and chosen domains
need not coincide with the site universes or library-selected pullbacks.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory

open Limits

universe k w v u

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [J.Subcanonical] [HasSheafify J (Type (max u v w))]

namespace GlueData

variable (D : GlueData (Sheaf J (Type (max u v w)))) [HasMulticoequalizer D.diagram]

/-- For `D : GlueData (Sheaf J (Type (max u v w)))` on a subcanonical site `J` on
`C : Type u` with `[Category.{v} C]`, `[HasSheafify J (Type (max u v w))]` and a selected
`[HasMulticoequalizer D.diagram]`, the canonical chart maps `D.ι i : D.U i ⟶ D.glued`
form an effective epimorphic family. Empty chart families are allowed. -/
theorem sheaf_ι_effectiveEpiFamily : EffectiveEpiFamily D.U D.ι :=
  GrothendieckTopology.effectiveEpiFamily_of_uliftYoneda_locally_factors
    J D.U D.glued D.ι
      (GrothendieckTopology.uliftYoneda_locally_factors_of_epi_sigmaDesc J D.U D.glued D.ι)

/-- For `D : GlueData (Sheaf J (Type (max u v w)))` on a subcanonical site `J` on
`C : Type u` with `[Category.{v} C]`, `[HasSheafify J (Type (max u v w))]` and a selected
`[HasMulticoequalizer D.diagram]`, `Sieve.ofArrows D.U D.ι` covers `D.glued` for
`Sheaf.canonicalTopology (Sheaf J (Type (max u v w)))`. Empty chart families are allowed. -/
theorem sheaf_ι_canonicalCover :
    Sieve.ofArrows D.U D.ι ∈ Sheaf.canonicalTopology (Sheaf J (Type (max u v w))) D.glued :=
  GrothendieckTopology.canonicalCover_of_uliftYoneda_locally_factors
    J D.U D.glued D.ι
      (GrothendieckTopology.uliftYoneda_locally_factors_of_epi_sigmaDesc J D.U D.glued D.ι)

end GlueData

namespace GrothendieckTopology

/-- Let `J` be a subcanonical topology on `C : Type u` with `[Category.{v} C]` and
`[HasSheafify J (Type (max u v w))]`. For `I : Type k` with
`[Small.{max u v w} I]`, an effective epimorphic family `p i : U i ⟶ X`, and
`f : Y ⟶ X`, any supplied objects `Q i` and maps `a i : Q i ⟶ U i`,
`q i : Q i ⟶ Y` satisfying `IsPullback (a i) (q i) (p i) f` form an effective
family `q`. No ambient-site pullbacks or fixed choice of the `Q i` is required. -/
theorem effectiveEpiFamily_pullback_of_isPullback
    {I : Type k} [Small.{max u v w} I]
    (U : I → Sheaf J (Type (max u v w))) (X : Sheaf J (Type (max u v w)))
    (p : ∀ i, U i ⟶ X) (h : EffectiveEpiFamily U p)
    {Y : Sheaf J (Type (max u v w))} (f : Y ⟶ X)
    (Q : I → Sheaf J (Type (max u v w))) (a : ∀ i, Q i ⟶ U i) (q : ∀ i, Q i ⟶ Y)
    (hQ : ∀ i, IsPullback (a i) (q i) (p i) f) : EffectiveEpiFamily Q q := by
  let : EffectiveEpiFamily U p := h
  have hlocal := uliftYoneda_locally_factors_of_epi_sigmaDesc J U X p
  exact effectiveEpiFamily_of_uliftYoneda_locally_factors J Q Y q
    (uliftYoneda_locally_factors_pullback J U X p hlocal f Q a q hQ)

end GrothendieckTopology

end CategoryTheory
