/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Group.OpenImageClosed

/-!
# Tests for open images of homomorphisms of group schemes
-/

@[expose] public section

namespace MathlibExtTest.AlgebraicGeometry.Group.OpenImageClosed

open _root_.AlgebraicGeometry CategoryTheory

/-- The image of a homomorphism of group schemes over a field with open image is open and closed. -/
example {k : Type} [Field k] {G G' : Scheme.{0}} {f : G ⟶ Spec (.of k)} {f' : G' ⟶ Spec (.of k)}
    [GrpObj (Over.mk f)] [GrpObj (Over.mk f')] (ψ : Over.mk f' ⟶ Over.mk f) [IsMonHom ψ]
    (h : IsOpen (Set.range ψ.left)) : IsClopen (Set.range ψ.left) :=
  ⟨isClosed_range_of_isOpen_range_of_isMonHom ψ h, h⟩

end MathlibExtTest.AlgebraicGeometry.Group.OpenImageClosed
