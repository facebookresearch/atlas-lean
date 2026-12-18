/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.Homological.TateCohomology.NaturalPeriodicity

open CategoryTheory TateCohomology

universe u

variable {R G : Type u} [CommRing R] [CommGroup G] [Fintype G]

variable (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)

noncomputable example (A : Rep R G) (n : ℤ) : tateCohomology A n ≅ tateCohomology A (n + 2) :=
  (periodicityNatIso g hg n).app A

example {A B : Rep R G} (f : A ⟶ B) (n : ℤ) :
    (tateCohomologyFunctor n).map f ≫ (periodicityNatIso g hg n).hom.app B =
      (periodicityNatIso g hg n).hom.app A ≫ (tateCohomologyFunctor (n + 2)).map f :=
  (periodicityNatIso g hg n).hom.naturality f

noncomputable example (A : Rep R G) : tateCohomology A (-1) ≅ tateCohomology A 1 :=
  (periodicityNatIso g hg (-1)).app A

example (A : Rep R G) (n : ℤ) :
    Nonempty (tateCohomology A n ≅ tateCohomology A (n + 2)) :=
  ⟨(periodicityNatIso g hg n).app A⟩
