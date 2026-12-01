/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.RootsSheafRepresentable

/-! Tests for `MathlibExt.AlgebraicGeometry.RootsSheafRepresentable`. -/

open AlgebraicGeometry CategoryTheory MathlibExt.AlgebraicGeometry.SmallEtaleTorsionCoefficients
open MathlibExt.AlgebraicGeometry.RootsOfUnityScheme

namespace RootsSheafRepresentableTest

#check @rootsSheafSectionsEquiv
#check @rootsSheafSectionsEquiv_map
#check @rootsSheafSectionsEquivHom

variable (X : Scheme.{0}) (G : MultiplicativeNormalization X)

/-- Sections of main's `μ₂` over an étale `X`-scheme are morphisms to the scheme `μ₂`. -/
noncomputable example (U : X.Etale) :
    (sectionsFunctor X U).obj (rootsSheaf X G 2) ≃
      ((Scheme.Etale.forget X).obj U ⟶ rootsOfUnityOver X 2) :=
  rootsSheafSectionsEquivHom X G 2 U

/-- Sections of main's `μ_l` over an étale `X`-scheme are `l`-th roots of unity, for every `l`. -/
noncomputable example (l : ℕ) (U : X.Etale) :
    (sectionsFunctor X U).obj (rootsSheaf X G l) ≃ rootsOfUnity l Γ(U.left, ⊤) :=
  rootsSheafSectionsEquiv X G l U

end RootsSheafRepresentableTest
