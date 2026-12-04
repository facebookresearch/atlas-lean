/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.FieldTheory.Galois.Compositum

/-!
# Tests for the Galois group of a compositum with a finite Galois extension

The isomorphism is restriction, and it identifies the orders of the two Galois groups.
-/

open IntermediateField

variable {F E : Type*} [Field F] [Field E] [Algebra F E] (K L : IntermediateField F E)
  [IsGalois F K] [FiniteDimensional F K]

/-- The isomorphism restricts automorphisms to `K`. -/
example (hsup : K ⊔ L = ⊤) (hinf : K ⊓ L = ⊥) (σ : Gal(E/L)) (x : K) :
    ((restrictRestrictAlgEquivMapMulEquiv K L hsup hinf σ) x : E) = σ x :=
  restrictRestrictAlgEquivMapHom_apply K L σ x

/-- The two Galois groups have the same order. -/
example (hsup : K ⊔ L = ⊤) (hinf : K ⊓ L = ⊥) : Nat.card Gal(E/L) = Nat.card Gal(K/F) :=
  Nat.card_congr (restrictRestrictAlgEquivMapMulEquiv K L hsup hinf).toEquiv
