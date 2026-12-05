/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.AlgebraicGeometry.Morphisms.EtaleLocus

/-! Tests for `MathlibExt.AlgebraicGeometry.Morphisms.EtaleLocus`. -/

open CategoryTheory AlgebraicGeometry

namespace MathlibExtTest.EtaleLocus

universe u

variable {X Y : Scheme.{u}}

-- An étale morphism is étale at every point.
example (f : X ⟶ Y) [Etale f] (x : X) : x ∈ f.etaleLocus := by
  rw [f.etaleLocus_eq_top]
  trivial

-- The étale locus is open, as a set of points.
example (f : X ⟶ Y) [LocallyOfFinitePresentation f] : IsOpen (f.etaleLocus : Set X) :=
  f.etaleLocus.2

-- Restricting to an open subscheme.
example (f : X ⟶ Y) [LocallyOfFinitePresentation f] (U : X.Opens) (x : U) :
    U.ι x ∈ f.etaleLocus ↔ x ∈ (U.ι ≫ f).etaleLocus := by
  rw [← Scheme.Hom.preimage_etaleLocus_eq]
  rfl

-- The affine case.
example {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap R S)))]
    (x : PrimeSpectrum S) (h : Algebra.IsEtaleAt R x.asIdeal) :
    x ∈ (Spec.map (CommRingCat.ofHom (algebraMap R S))).etaleLocus :=
  (Spec.mem_etaleLocus_specMap_iff x).2 h

-- Composing with an open immersion of the target keeps a point in the étale locus.
example {Z : Scheme.{u}} (f : X ⟶ Y) (e : Y ⟶ Z) [IsOpenImmersion e]
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation (f ≫ e)] (x : X)
    (h : x ∈ f.etaleLocus) : x ∈ (f ≫ e).etaleLocus :=
  (Scheme.Hom.mem_etaleLocus_comp_iff_of_isOpenImmersion f e x).2 h

end MathlibExtTest.EtaleLocus
