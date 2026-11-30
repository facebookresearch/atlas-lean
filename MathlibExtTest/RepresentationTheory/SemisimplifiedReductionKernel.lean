/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.SemisimplifiedReductionKernel

open Matrix.GeneralLinearGroup

/-- The semisimplified reduction with its kernel, specialized to the local ring `ℚ` and `n = 2`. -/
example {G : Type} [Group G] (ρ : G →* GL (Fin 2) ℚ) :
    ∃ φ : G →* GL (Fin 2) (IsLocalRing.ResidueField ℚ),
      Representation.IsSemisimpleRepresentation
        ((stdRep (Fin 2) (IsLocalRing.ResidueField ℚ)).comp φ) ∧
      (∀ g, ((stdRep (Fin 2) (IsLocalRing.ResidueField ℚ)).comp φ g).charpoly =
        ((ρ g : Matrix (Fin 2) (Fin 2) ℚ).charpoly).map (IsLocalRing.residue ℚ)) ∧
      ∀ σ, (ρ σ : Matrix (Fin 2) (Fin 2) ℚ).map (IsLocalRing.residue ℚ) = 1 → φ σ = 1 :=
  exists_semisimple_reduction_ker_le ρ
