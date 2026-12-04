/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.BrauerNesbitt

open Matrix.GeneralLinearGroup

-- Semisimple representations of a group with the same `det(1 - φ(s) T)` are conjugate.
example {k G : Type*} [Field k] [Group G] {n : ℕ} (φ ψ : G →* GL (Fin n) k)
    [IsSemisimpleModule (MonoidAlgebra k G)
      (Representation.asModule ((stdRep (Fin n) k).comp φ))]
    [IsSemisimpleModule (MonoidAlgebra k G)
      (Representation.asModule ((stdRep (Fin n) k).comp ψ))]
    (h : ∀ s, (φ s : Matrix (Fin n) (Fin n) k).charpolyRev =
      (ψ s : Matrix (Fin n) (Fin n) k).charpolyRev) :
    ∃ g : GL (Fin n) k, ∀ s, ψ s = g * φ s * g⁻¹ :=
  exists_conj_eq_of_charpolyRev_eq φ ψ h
