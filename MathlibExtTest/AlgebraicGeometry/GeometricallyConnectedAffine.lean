/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeometricallyConnectedAffine

/-!
# Tests for geometric connectedness of affine schemes
-/

@[expose] public section

namespace MathlibExtTest.AlgebraicGeometry.GeometricallyConnectedAffine

open _root_.AlgebraicGeometry TensorProduct

/-- A geometrically connected algebra gives a geometrically connected spectrum. -/
example {k : Type} [Field k] (A : Type) [CommRing A] [Algebra k A]
    (h : ∀ (K : Type) [Field K] [Algebra k K], ConnectedSpace (PrimeSpectrum (A ⊗[k] K))) :
    GeometricallyConnected (Spec.map (CommRingCat.ofHom (algebraMap k A))) :=
  (geometricallyConnected_spec_iff A).2 h

end MathlibExtTest.AlgebraicGeometry.GeometricallyConnectedAffine
