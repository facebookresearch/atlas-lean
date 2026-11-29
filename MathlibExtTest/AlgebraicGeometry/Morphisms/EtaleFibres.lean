/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Morphisms.EtaleFibres

/-!
# Tests for étale morphisms as the flat morphisms with étale fibres
-/

@[expose] public section

namespace MathlibExtTest.AlgebraicGeometry.Morphisms.EtaleFibres

open _root_.AlgebraicGeometry

/-- A flat morphism locally of finite presentation whose fibres are étale is étale. -/
example {X Y : Scheme} (f : X ⟶ Y) [LocallyOfFinitePresentation f] [Flat f]
    (H : ∀ y, Etale (f.fiberToSpecResidueField y)) : Etale f :=
  (etale_iff_flat_and_etale_fiberToSpecResidueField f).mpr ⟨inferInstance, H⟩

/-- The fibres of an étale morphism are étale. -/
example {X Y : Scheme} (f : X ⟶ Y) [Etale f] (y : Y) : Etale (f.fiberToSpecResidueField y) :=
  ((etale_iff_flat_and_etale_fiberToSpecResidueField f).mp inferInstance).2 y

/-- An algebra of finite type whose fibres are formally unramified is formally unramified. -/
example {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Algebra.FiniteType R S]
    (H : ∀ (p : Ideal R) [p.IsPrime], Algebra.FormallyUnramified p.ResidueField (p.Fiber S)) :
    Algebra.FormallyUnramified R S :=
  Algebra.formallyUnramified_of_formallyUnramified_fiber H

end MathlibExtTest.AlgebraicGeometry.Morphisms.EtaleFibres
