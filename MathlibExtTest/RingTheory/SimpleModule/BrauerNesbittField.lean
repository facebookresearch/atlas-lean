/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.SimpleModule.BrauerNesbittField

-- Semisimple modules with the same characteristic polynomials on a spanning set are isomorphic.
example {k A M N : Type*} [Field k] [Ring A] [Algebra k A] [AddCommGroup M] [Module A M]
    [Module k M] [IsScalarTower k A M] [FiniteDimensional k M] [IsSemisimpleModule A M]
    [AddCommGroup N] [Module A N] [Module k N] [IsScalarTower k A N] [FiniteDimensional k N]
    [IsSemisimpleModule A N]
    (h : ∀ a : A, (DistribSMul.toLinearMap k M a).charpoly =
      (DistribSMul.toLinearMap k N a).charpoly) :
    Nonempty (M ≃ₗ[A] N) :=
  IsSemisimpleModule.nonempty_linearEquiv_of_charpoly_eq (X := Set.univ) Submodule.span_univ
    fun a _ => h a

-- Over any field, equality on a spanning set gives equality everywhere.
example {k A M N : Type*} [Field k] [Ring A] [Algebra k A] [AddCommGroup M] [Module A M]
    [Module k M] [IsScalarTower k A M] [FiniteDimensional k M] [AddCommGroup N] [Module A N]
    [Module k N] [IsScalarTower k A N] [FiniteDimensional k N] {X : Set A}
    (hX : Submodule.span k X = ⊤)
    (h : ∀ a ∈ X, (DistribSMul.toLinearMap k M a).charpoly =
      (DistribSMul.toLinearMap k N a).charpoly) (a : A) :
    (DistribSMul.toLinearMap k M a).charpoly = (DistribSMul.toLinearMap k N a).charpoly :=
  Module.End.charpoly_eq_of_charpoly_eq_of_span_eq_top_baseChange hX h a
