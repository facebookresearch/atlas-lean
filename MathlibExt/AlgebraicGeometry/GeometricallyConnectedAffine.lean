/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Geometric connectedness of affine schemes

* `AlgebraicGeometry.geometricallyConnected_spec_iff`: `Spec A` is geometrically connected over a
  field `k` if and only if `Spec (A ⊗[k] K)` is connected for every field extension `K/k`.

The base change of `Spec A` to `Spec K` is `Spec (A ⊗[k] K)` (`pullbackSpecIso`).

Reference: the Stacks project, Varieties, Lemma 33.7.5 (Tag 0386); Algebra, Definition 10.48.3
(Tag 037T).
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits TensorProduct

universe u

namespace AlgebraicGeometry

/-- **Geometric connectedness of affine schemes.** Let `A` be an algebra over a field `k`. Then
`Spec A` is geometrically connected over `k` if and only if the `k`-algebra `A` is geometrically
connected, that is, `Spec (A ⊗[k] K)` is connected for every field extension `K/k`. -/
theorem geometricallyConnected_spec_iff {k : Type u} [Field k] (A : Type u) [CommRing A]
    [Algebra k A] :
    GeometricallyConnected (Spec.map (CommRingCat.ofHom (algebraMap k A))) ↔
      ∀ (K : Type u) [Field K] [Algebra k K], ConnectedSpace (PrimeSpectrum (A ⊗[k] K)) := by
  rw [geometricallyConnected_iff, geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  refine forall_congr' fun K => ?_
  refine ⟨fun h _ _ => ?_, fun h _ _ => ?_⟩
  · exact ((pullbackSpecIso k A K).hom.homeomorph.connectedSpace_iff).1 inferInstance
  · exact ((pullbackSpecIso k A K).hom.homeomorph.connectedSpace_iff).2 h

end AlgebraicGeometry
