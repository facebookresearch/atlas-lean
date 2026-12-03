/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.SemisimplifiedReduction

open IsLocalRing

/-- `residueRep ρ g` acts by the matrix `ρ g` with its entries reduced modulo the maximal ideal. -/
example {O : Type} [CommRing O] [IsLocalRing O] {G : Type} [Group G] (ρ : G →* GL (Fin 2) O)
    (g : G) (v : Fin 2 → ResidueField O) :
    Matrix.GeneralLinearGroup.residueRep ρ g v =
      ((ρ g : Matrix (Fin 2) (Fin 2) O).map (residue O)).mulVec v :=
  rfl

/-- The reduction of the trivial representation is trivial. -/
example {O : Type} [CommRing O] [IsLocalRing O] {G : Type} [Group G] (g : G)
    (v : Fin 2 → ResidueField O) :
    Matrix.GeneralLinearGroup.residueRep (1 : G →* GL (Fin 2) O) g v = v := by
  simp [Matrix.GeneralLinearGroup.residueRep]

/-- The semisimplified reduction has the size of the matrices. -/
example {O : Type} [CommRing O] [IsLocalRing O] {G : Type} [Group G] (ρ : G →* GL (Fin 2) O) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module (ResidueField O) W)
      (_ : FiniteDimensional (ResidueField O) W) (φ : Representation (ResidueField O) G W),
      φ.IsSemisimpleRepresentation ∧ Module.finrank (ResidueField O) W = 2 ∧
        ∀ g, (φ g).charpoly = ((ρ g : Matrix (Fin 2) (Fin 2) O).charpoly).map (residue O) := by
  obtain ⟨W, _, _, _, φ, hφ, hd, hc⟩ :=
    Matrix.GeneralLinearGroup.exists_isSemisimpleRepresentation_charpoly_eq_map ρ
  exact ⟨W, _, _, _, φ, hφ, by rw [hd, Fintype.card_fin], hc⟩
