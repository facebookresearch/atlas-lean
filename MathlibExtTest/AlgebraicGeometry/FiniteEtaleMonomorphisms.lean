/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.FiniteEtaleMonomorphisms

/-! # Tests for monomorphisms of finite étale coverings -/

open CategoryTheory Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.EtaleFibreFrobenius
open FiniteEtaleOver (mono_iff_and_isColimit)

universe u

variable {X : Scheme.{u}}

-- A monomorphism induces an isomorphism onto a direct summand, in the form of the field
-- `monoInducesIsoOnDirectSummand` of `PreGaloisCategory`.
example {Y' Y : FiniteEtaleOver X} (i : Y' ⟶ Y) [Mono i] :
    ∃ (Z : FiniteEtaleOver X) (u : Z ⟶ Y), Nonempty (IsColimit (BinaryCofan.mk i u)) := by
  obtain ⟨V, h, -, hc⟩ := (mono_iff_and_isColimit i).2 inferInstance
  exact ⟨_, _, hc⟩

-- The identity of a covering has closed image.
example (Y : FiniteEtaleOver X) : IsClosed (Set.range (𝟙 Y : Y ⟶ Y).left) :=
  ((mono_iff_and_isColimit (𝟙 Y)).1.1 inferInstance).2

-- An isomorphism of coverings has an open immersion as underlying morphism of schemes.
example {Y' Y : FiniteEtaleOver X} (e : Y' ≅ Y) : IsOpenImmersion e.hom.left :=
  ((mono_iff_and_isColimit e.hom).1.1 inferInstance).1

-- Conversely, an open immersion with closed image is a monomorphism of coverings.
example {Y' Y : FiniteEtaleOver X} (i : Y' ⟶ Y) [IsOpenImmersion i.left]
    (h : IsClosed (Set.range i.left)) : Mono i :=
  (mono_iff_and_isColimit i).1.2 ⟨inferInstance, h⟩

-- The complement of a monomorphism has as underlying set the complement of its image.
example {Y' Y : FiniteEtaleOver X} (i : Y' ⟶ Y) [Mono i] :
    ∃ V : Y.left.Opens, (V : Set Y.left) = (Set.range i.left)ᶜ ∧ finiteEtale (V.ι ≫ Y.hom) := by
  obtain ⟨V, h, hV, -⟩ := (mono_iff_and_isColimit i).2 inferInstance
  exact ⟨V, hV, h⟩
