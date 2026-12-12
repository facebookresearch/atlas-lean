/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`Mathlib/AlgebraicGeometry/Sites/Proetale.lean` (Mathlib):
Copyright (c) 2026 Jiedong Jiang, Christian Merten. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Jiedong Jiang, Christian Merten
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.CategoryTheory.Functor.Flat
public import Mathlib.CategoryTheory.Sites.Canonical
public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver

/-!
# The étale topologies are subcanonical

Mathlib proves that the fpqc, fppf and pro-étale topologies on schemes are subcanonical. This
file deduces the same for the étale topologies:

* `AlgebraicGeometry.Scheme.etaleTopology_subcanonical`: the big étale topology is subcanonical,
  since it is coarser than the pro-étale topology;
* `AlgebraicGeometry.Scheme.smallEtaleTopology_subcanonical`: **the small étale site of a scheme
  `X` is subcanonical**, that is, for every scheme `P` étale over `X` the presheaf
  `U ↦ Hom_X(U, P)` on the small étale site is a sheaf. The forgetful functor
  `X.Etale ⥤ Over X` is fully faithful, and it is continuous for the topology on `Over X`
  localized from the étale topology
  (`AlgebraicGeometry.Scheme.Etale.isContinuous_forget`), which is subcanonical;
* `AlgebraicGeometry.Scheme.Etale.isSheaf_overHom` and
  `AlgebraicGeometry.Scheme.Etale.isSheaf_hom`: more generally, for every scheme `T` over `X` the
  presheaf `U ↦ Hom_X(U, T)` on the small étale site is a sheaf, and so is `U ↦ Hom(U, T)` for
  every scheme `T`;
* `AlgebraicGeometry.Scheme.smallEtaleSite_subcanonical`: the three statements above together,
  the étale topology and the small étale site being subcanonical and the sheaves of morphisms.

The proof follows Mathlib's treatment of the small pro-étale site
(`AlgebraicGeometry.Scheme.ProEt.topology`).
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme

-- The big étale topology is coarser than the pro-étale topology, which is subcanonical.
instance etaleTopology_subcanonical : etaleTopology.{u}.Subcanonical :=
  .of_le etaleTopology_le_proetaleTopology

variable (X : Scheme.{u})

namespace Etale

-- The forgetful functor from the small étale site to schemes over `X` is locally cover dense.
-- Typeclass search does not find `IsStableUnderComposition @Etale` from `IsMultiplicative`,
-- so it is supplied locally.
instance locallyCoverDense_forget :
    (Etale.forget X).LocallyCoverDense (etaleTopology.over X) :=
  haveI : MorphismProperty.IsStableUnderComposition @AlgebraicGeometry.Etale.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  locallyCoverDense_of_le X le_rfl

-- It preserves finite limits, hence is representably flat.
instance representablyFlat_forget : RepresentablyFlat (Etale.forget X) :=
  flat_of_preservesFiniteLimits _

-- The forgetful functor is continuous, being representably flat and cover preserving: the small
-- étale topology is the topology on `X.Etale` restricted from `Over X`.
instance isContinuous_forget :
    (Etale.forget X).IsContinuous X.smallEtaleTopology (etaleTopology.over X) :=
  Functor.isContinuous_iff_coverPreserving.mpr
    (@Functor.coverPreserving_restrictedTopology _ _ _ _ (Etale.forget X) _
      (locallyCoverDense_forget X) _ _)

-- The functor taking an étale `X`-scheme to its underlying scheme is continuous for the small
-- and the big étale topologies.
instance isContinuous_forget_comp_overForget :
    (Etale.forget X ⋙ Over.forget X).IsContinuous X.smallEtaleTopology etaleTopology :=
  Functor.isContinuous_comp _ _ _ (etaleTopology.over X) _

end Etale

-- The small étale site is subcanonical: see the module docstring.
instance smallEtaleTopology_subcanonical : X.smallEtaleTopology.Subcanonical :=
  GrothendieckTopology.subcanonical_of_full_of_faithful (Etale.forget X) _
    (etaleTopology.over X)

namespace Etale

/-- For a scheme `T` over `X`, the presheaf `U ↦ Hom_X(U, T)` on the small étale site of `X`
is a sheaf. -/
lemma isSheaf_overHom (T : Over X) :
    Presheaf.IsSheaf X.smallEtaleTopology ((Etale.forget X).op ⋙ yoneda.obj T) :=
  haveI := GrothendieckTopology.subcanonical_over etaleTopology.{u} X
  Functor.op_comp_isSheaf (Etale.forget X) X.smallEtaleTopology (etaleTopology.over X)
    ((etaleTopology.over X).yoneda.obj T)

/-- For a scheme `T`, the presheaf `U ↦ Hom(U, T)` on the small étale site of `X` is a sheaf. -/
lemma isSheaf_hom (T : Scheme.{u}) :
    Presheaf.IsSheaf X.smallEtaleTopology
      ((Etale.forget X ⋙ Over.forget X).op ⋙ yoneda.obj T) :=
  Functor.op_comp_isSheaf (Etale.forget X ⋙ Over.forget X) X.smallEtaleTopology etaleTopology
    (etaleTopology.yoneda.obj T)

end Etale

/-- **The small étale site is subcanonical.** Let `X` be a scheme.

1. The étale topology on the category of schemes is subcanonical: every representable presheaf
   `Hom(-, T)` is a sheaf.
2. The small étale topology on the category of schemes étale over `X` is subcanonical.
3. For every scheme `T` over `X`, the presheaf `U ↦ Hom_X(U, T)` on the small étale site of `X`
   is a sheaf; and for every scheme `T`, so is `U ↦ Hom(U, T)`.

Source: the Stacks Project, Lemma 35.13.7 (Tag 023Q) and Lemma 59.15.8 (Tag 03O3), that
representable presheaves on schemes satisfy the sheaf condition for the fpqc topology, and
Section 34.4 (Tag 0214), the étale topology. The three items are derived here: item 1 from the
étale topology being coarser than the pro-étale topology, which Mathlib proves subcanonical, and
items 2 and 3 by restricting along the fully faithful, continuous inclusion of the small étale
site into schemes over `X`. -/
theorem smallEtaleSite_subcanonical :
    etaleTopology.{u}.Subcanonical ∧ X.smallEtaleTopology.Subcanonical ∧
      (∀ T : Over X,
        Presheaf.IsSheaf X.smallEtaleTopology ((Etale.forget X).op ⋙ yoneda.obj T)) ∧
      ∀ T : Scheme.{u}, Presheaf.IsSheaf X.smallEtaleTopology
        ((Etale.forget X ⋙ Over.forget X).op ⋙ yoneda.obj T) :=
  ⟨inferInstance, inferInstance, Etale.isSheaf_overHom X, Etale.isSheaf_hom X⟩

end AlgebraicGeometry.Scheme
