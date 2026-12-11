/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.SimpleModule.SemisimpleDescent

open Matrix.GeneralLinearGroup

-- The descent theorem for two-dimensional representations.
example {G k K : Type} [Group G] [Field k] [Field K] [Algebra k K] [FiniteDimensional k K]
    [IsGalois k K] (ρ : G →* GL (Fin 2) k)
    [IsSemisimpleModule (MonoidAlgebra K G) (Representation.asModule
      ((stdRep (Fin 2) K).comp ((map (algebraMap k K)).comp ρ)))] :
    IsSemisimpleModule (MonoidAlgebra k G)
      (Representation.asModule ((stdRep (Fin 2) k).comp ρ)) :=
  isSemisimpleModule_asModule_of_map (K := K) ρ
