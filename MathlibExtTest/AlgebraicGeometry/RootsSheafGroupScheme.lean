/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.RootsSheafGroupScheme

/-! Tests for `MathlibExt.AlgebraicGeometry.RootsSheafGroupScheme`. -/

open AlgebraicGeometry CategoryTheory MathlibExt.AlgebraicGeometry.SmallEtaleTorsionCoefficients
open MathlibExt.AlgebraicGeometry.RootsOfUnityScheme Opposite
open scoped CategoryTheory.MonObj

namespace RootsSheafGroupSchemeTest

#check @kummerExactness_and_rootsSheaf_representedBy
#check @rootsSheafSectionsAddEquiv
#check @homEquivRootsOfUnity_mul

variable (X : Scheme.{0}) (G : MultiplicativeNormalization X)

/-- Over a scheme on which `2` is invertible, the Kummer sequence for `l = 2` is exact and main's
`μ₂` is represented by the finite étale group scheme `μ₂`. -/
example (h : IsUnit (2 : Γ(X, ⊤))) : KummerExactness X G 2 ∧
    IsFinite (rootsOfUnitySchemeHom X 2) ∧ Etale (rootsOfUnitySchemeHom X 2) :=
  ⟨(kummerExactness_and_rootsSheaf_representedBy X G 2 (by exact_mod_cast h)).1,
    (kummerExactness_and_rootsSheaf_representedBy X G 2 (by exact_mod_cast h)).2.1,
    (kummerExactness_and_rootsSheaf_representedBy X G 2 (by exact_mod_cast h)).2.2.1⟩

/-- The group isomorphism sends a sum of sections to the product of morphisms to `μ₃`. -/
example (U : X.Etale)
    (s t : ((sheafSections X.smallEtaleTopology (ModuleCat.{1} Scalar)).obj (op U)).obj
      (rootsSheaf X G 3)) :
    rootsSheafSectionsAddEquiv X G 3 U (s + t) =
      rootsSheafSectionsAddEquiv X G 3 U s + rootsSheafSectionsAddEquiv X G 3 U t :=
  map_add _ s t

end RootsSheafGroupSchemeTest
