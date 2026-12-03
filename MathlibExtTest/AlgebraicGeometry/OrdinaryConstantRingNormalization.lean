/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.OrdinaryConstantRingNormalization

open CategoryTheory CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry.OrdinaryConstantCoefficientModels
open MathlibExt.AlgebraicGeometry.OrdinarySchemeModuleFamilies
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle

-- The exposed degree-zero identification computes to the coefficient map in an importer.
example (A : OrdinaryAlgebras) (N : ShuffleAlgebraFunctor ℤ)
    (x : (N.functor.obj (constantCoefficients.obj A)).X.X 0) :
    coefficient (constantCoefficients.obj A) 0
        (((N.model (constantCoefficients.obj A)).complexIso.hom.f 0).hom x) =
      (ordinary_constant_ring_source A N).degree_zero.hom x := by
  rfl

-- The actual Moore coefficient map, not merely some isomorphism, gives unique lifts.
example (A : OrdinaryAlgebras) (N : ShuffleAlgebraFunctor ℤ) (a : A) :
    ∃! x : (N.functor.obj (constantCoefficients.obj A)).X.X 0,
      coefficient (constantCoefficients.obj A) 0
        (((N.model (constantCoefficients.obj A)).complexIso.hom.f 0).hom x) = a := by
  have c := ordinary_constant_ring_source A N
  let e := c.degree_zero
  refine ⟨e.inv a, ?_, ?_⟩
  · exact (c.coefficient_zero (e.inv a)).trans (Iso.inv_hom_id_apply e a)
  · intro y hy
    apply (ConcreteCategory.bijective_of_isIso e.hom).injective
    exact (c.coefficient_zero y).symm.trans (hy.trans (Iso.inv_hom_id_apply e a).symm)

-- A differential out of degree zero cannot carry a hidden positive-degree summand.
example (A : OrdinaryAlgebras) (N : ShuffleAlgebraFunctor ℤ) :
    (N.functor.obj (constantCoefficients.obj A)).X.d 0 1 = 0 :=
  ((ordinary_constant_ring_source A N).off_zero 1 (by decide)).eq_of_tgt _ _
