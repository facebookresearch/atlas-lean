/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.GaloisDescentFiniteFieldMatrix

open Matrix.GeneralLinearGroup

-- A Galois-stable semisimple representation over a finite field is realizable over the base field.
example {k K G n : Type*} [Field k] [Field K] [Algebra k K] [Finite k] [Finite K] [Group G]
    [Fintype n] [DecidableEq n] (φ : G →* GL n K)
    [IsSemisimpleModule (MonoidAlgebra K G) (Representation.asModule ((stdRep n K).comp φ))]
    (h : ∀ σ : K ≃ₐ[k] K, ∃ g : GL n K, ∀ s : G, map (σ : K →+* K) (φ s) = g * φ s * g⁻¹) :
    ∃ (ρ : G →* GL n k) (g : GL n K), ∀ s : G, φ s = g * map (algebraMap k K) (ρ s) * g⁻¹ :=
  exists_conj_map_of_galoisStable φ h
