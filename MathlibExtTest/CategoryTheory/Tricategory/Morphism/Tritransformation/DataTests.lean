/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
import MathlibExt.CategoryTheory.Tricategory.Morphism.Tritransformation.Data

/-!
# Tritransformation data tests

Generic check of `thetaEquiv_hom` for arbitrary tritransformation data.
-/

namespace CategoryTheory.Tricategory.TritransDataTests

open CategoryTheory Bicategory Pseudofunctor TricategoryStruct TricategoryData Tricategory

universe u v w x

variable {S : Type u} [TricategoryStruct.{x, w, v, u} S]
  {T : Type u} [TricategoryStruct.{x, w, v, u} T]
  {F G : TrihomData S T} (θ : TritransData F G) {a b : S} (f : a ⟶ b)

example : (θ.thetaEquiv f).hom = θ.thetaApp f :=
  TritransData.thetaEquiv_hom θ f

end CategoryTheory.Tricategory.TritransDataTests
