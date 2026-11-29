/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Category.ModuleCat.Monoidal.Universe
public import MathlibExt.CategoryTheory.Monoidal.TorLinearity
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Monoidal.Tor

/-!
# Linearity of Tor in maps of its first coefficient

Let R be a commutative ring in universe nr and coefficient carriers lie in W=max(nr,nm). Fix an
R-module Y and q∈ℕ. For modules X₁,X₂, the map f↦Tor_q^R(f,id_Y) from Hom_R(X₁,X₂) to
Hom_R(Tor_q(X₁,Y),Tor_q(X₂,Y)) is R-linear.

The scalar-linear Tor bifunctor supplies these maps through its general first-coefficient
linear map. The coefficient height nm is independent of nr; neither coefficient is required
to be flat or projective.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped ModuleCat.UniverseTensor

namespace ModuleCat.UniverseTensor
universe nr nm
variable (R₇ : Type nr) [CommRing R₇]

/-- Let R be commutative in universe nr and X₁,X₂,Y R-modules in W=max(nr,nm), with nm independent.
For q∈ℕ, this is the R-linear map Hom_R(X₁,X₂)→Hom_R(Tor_q^R(X₁,Y),Tor_q^R(X₂,Y)) sending f to
Tor_q^R(f,id_Y). It satisfies Tor_q(f+g,id_Y)=Tor_q(f,id_Y)+Tor_q(g,id_Y) and
Tor_q(r•f,id_Y)=r•Tor_q(f,id_Y). -/
def nativeTorFirstMapLinear {X₁ X₂ : ModuleCat.{max nr nm} R₇}
    (Y : ModuleCat.{max nr nm} R₇) (q : ℕ) :
    (X₁ ⟶ X₂) →ₗ[R₇]
      (((Tor (ModuleCat.{max nr nm} R₇) q).obj X₁).obj Y ⟶
        ((Tor (ModuleCat.{max nr nm} R₇) q).obj X₂).obj Y) :=
  CategoryTheory.torFirstMapLinear (ModuleCat.{max nr nm} R₇) R₇ Y q

end ModuleCat.UniverseTensor
