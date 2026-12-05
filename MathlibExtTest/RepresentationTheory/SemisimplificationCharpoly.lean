/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.SemisimplificationCharpoly

open MetaMathlibExt.Semisimplification

-- The trivial representation of a group on `k²` has a semisimplification of dimension `2`.
example (k : Type) [Field k] (G : Type) [Group G] :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module k W) (_ : FiniteDimensional k W)
      (σ : Representation k G W), σ.IsSemisimpleRepresentation ∧
        Module.finrank k W = Module.finrank k (Fin 2 → k) ∧
        ∀ g : G, (σ g).charpoly = ((Representation.trivial k G (Fin 2 → k)) g).charpoly :=
  exists_semisimple_charpoly_eq (Representation.trivial k G (Fin 2 → k))
