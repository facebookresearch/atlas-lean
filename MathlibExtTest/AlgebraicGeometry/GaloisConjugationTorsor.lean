/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.GaloisConjugationTorsor

/-! Tests for `MathlibExt.AlgebraicGeometry.GaloisConjugationTorsor`. -/

open CategoryTheory AlgebraicGeometry MathlibExt.AlgebraicGeometry.AbelianSchemes
open CategoryTheory.MonoidalCategory
open MathlibExt.AlgebraicGeometry.GeometricAdicGaloisOperators

namespace GaloisConjugationTorsorTest

#check @translationPairing
#check @MultiplicationGaloisCovering
#check @multiplicationGaloisCovering
#check @torsionModule
#check @torsionModuleIso
#check @Scheme.Etale.GaloisCovering.comp_smulLeft_comp

variable {k : Type} [Field k] (K : Type) [Field K] [Algebra k K] (A : AbelianScheme (Spec (.of k)))
  (n : ℤ)

local notation "AK" => AbelianScheme.model (AbelianScheme.baseChange A (fieldMap k K))
local notation "pt" => 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ AK
local notation "A_[" n "]" => AddSubgroup.torsionBy (Additive (pt)) n

open CategoryTheory.MonObj in
/-- The Galois covering of multiplication by `n` acts by translations. -/
example (H : MultiplicationGaloisCovering K A n) (a : A_[n]) :
    ((multiplicationGaloisCovering K A n H).act a).left =
      (GrpObj.mulRight (Additive.toMul a.1)).hom.left :=
  rfl

/-- The action `s` of `σ` on the coefficient module is Galois conjugation of points. -/
example (σ : K ≃ₐ[k] K) (x : torsionModule K A n) :
    ((torsionModuleIso K A n σ).hom.hom x).down = galoisTorsionEquiv K A σ n x.down :=
  rfl

end GaloisConjugationTorsorTest
