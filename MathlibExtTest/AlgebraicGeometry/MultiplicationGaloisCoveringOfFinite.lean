/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.MultiplicationGaloisCoveringOfFinite

/-! Tests for `MathlibExt.AlgebraicGeometry.MultiplicationGaloisCoveringOfFinite`. -/

open CategoryTheory AlgebraicGeometry MathlibExt.AlgebraicGeometry.AbelianSchemes
open CategoryTheory.MonoidalCategory
open MathlibExt.AlgebraicGeometry.GeometricAdicGaloisOperators

namespace MultiplicationGaloisCoveringOfFiniteTest

#check @multiplicationGaloisCovering_of_finite
#check @finite_torsionPoints

variable {k : Type} [Field k] (K : Type) [Field K] [Algebra k K] [IsSepClosed K]
  (A : AbelianScheme (Spec (.of k))) (n : ℤ)

local notation "AK" => AbelianScheme.model (AbelianScheme.baseChange A (fieldMap k K))
local notation "pt" => 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ AK
local notation "A_[" n "]" => AddSubgroup.torsionBy (Additive (pt)) n

open CategoryTheory.MonObj in
/-- Under the hypotheses, multiplication by `n` is a Galois covering of `A_K` with group `A_n(K)`,
and `A_n(K)` is finite. -/
noncomputable example (he : Etale ((A.baseChange (fieldMap k K)).multiplication n).left)
    (hf : IsFinite ((A.baseChange (fieldMap k K)).multiplication n).left)
    (hs : Surjective ((A.baseChange (fieldMap k K)).multiplication n).left) :
    Scheme.Etale.GaloisCovering (geometricFibre A.model K) A_[n] × PLift (Finite A_[n]) :=
  ⟨multiplicationGaloisCovering K A n (multiplicationGaloisCovering_of_finite K A n he hf hs),
    ⟨inferInstance⟩⟩

end MultiplicationGaloisCoveringOfFiniteTest
