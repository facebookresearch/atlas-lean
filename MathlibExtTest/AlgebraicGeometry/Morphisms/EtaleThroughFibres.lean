/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.AlgebraicGeometry.Morphisms.EtaleThroughFibres

/-! Tests for `MathlibExt.AlgebraicGeometry.Morphisms.EtaleThroughFibres`. -/

open CategoryTheory Limits AlgebraicGeometry

namespace MathlibExtTest.EtaleThroughFibres

universe u

-- An étale morphism over `S` is étale at every point of every fibre map.
example {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y) [Etale f.left] (x : X.left) :
    haveI := Over.locallyOfFinitePresentation_fiberHom f (X.hom x)
    X.hom.asFiber x ∈ (Over.fiberHom f (X.hom x)).etaleLocus := by
  rw [← mem_etaleLocus_iff_mem_etaleLocus_fiberHom, Scheme.Hom.etaleLocus_eq_top]
  trivial

-- The page form, from the fibre to the morphism.
example {S : Scheme.{u}} {X Y : Over S} [LocallyOfFinitePresentation X.hom]
    [LocallyOfFinitePresentation Y.hom] (f : X ⟶ Y) [Flat f.left] (x : X.left)
    (h : haveI := Over.locallyOfFinitePresentation_left f
      haveI := Over.locallyOfFinitePresentation_fiberHom f (X.hom x)
      X.hom.asFiber x ∈ (Over.fiberHom f (X.hom x)).etaleLocus) :
    haveI := Over.locallyOfFinitePresentation_left f
    x ∈ f.left.etaleLocus :=
  (Over.mem_etaleLocus_iff_mem_etaleLocus_fiberHom_of_locallyOfFinitePresentation f x).2 h

-- The general criterion, from the fibre to the morphism.
example {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y) [Flat f.left]
    [LocallyOfFinitePresentation f.left] (x : X.left)
    (h : haveI := Over.locallyOfFinitePresentation_fiberHom f (X.hom x)
      X.hom.asFiber x ∈ (Over.fiberHom f (X.hom x)).etaleLocus) : x ∈ f.left.etaleLocus :=
  (mem_etaleLocus_iff_mem_etaleLocus_fiberHom f x).2 h

end MathlibExtTest.EtaleThroughFibres
