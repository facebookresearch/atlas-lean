/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.SemisimplificationCharpoly
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The semisimplified reduction of an integral representation

For a commutative local ring `O` with residue field `k`, the reduction modulo the maximal ideal of a
representation `ρ : G →* GL n O` has a semisimplification whose characteristic polynomials are the
reductions of those of `ρ`
(`Matrix.GeneralLinearGroup.exists_isSemisimpleRepresentation_charpoly_eq_map`).
-/

@[expose] public section

open Module

universe u

namespace Matrix.GeneralLinearGroup

open IsLocalRing

universe v

-- The reduction of a representation in `GL n O` modulo the maximal ideal of the local ring `O`.
noncomputable def residueRep {O : Type u} [CommRing O] [IsLocalRing O] {G : Type*} [Group G]
    {n : Type v} [Fintype n] [DecidableEq n] (ρ : G →* GL n O) :
    Representation (ResidueField O) G (n → ResidueField O) :=
  (Matrix.toLinAlgEquiv' : Matrix n n (ResidueField O) ≃ₐ[ResidueField O] _).toMonoidHom.comp
    ((Units.coeHom _).comp ((Matrix.GeneralLinearGroup.map (residue O)).comp ρ))

theorem charpoly_residueRep {O : Type u} [CommRing O] [IsLocalRing O] {G : Type*} [Group G]
    {n : Type v} [Fintype n] [DecidableEq n] (ρ : G →* GL n O) (g : G) :
    (residueRep ρ g).charpoly = ((ρ g : Matrix n n O).charpoly).map (residue O) := by
  rw [← Matrix.charpoly_map]
  change (Matrix.toLin' ((ρ g : Matrix n n O).map (residue O))).charpoly = _
  rw [← LinearMap.charpoly_toMatrix _ (Pi.basisFun _ n), LinearMap.toMatrix_eq_toMatrix',
    LinearMap.toMatrix'_toLin']

-- **The semisimplified reduction of an integral representation.** For a commutative local ring
-- `O` with residue field `k` and a representation `ρ : G →* GL n O`, there is a semisimple
-- representation `φ` of `G` on a `k`-space of dimension `n` with `det (T - φ g)` the reduction of
-- `det (T - ρ g)` for every `g ∈ G`: the semisimplification of the reduction of `ρ`.
theorem exists_isSemisimpleRepresentation_charpoly_eq_map {O : Type u} [CommRing O]
    [IsLocalRing O] {G : Type*} [Group G] {n : Type v} [Fintype n] [DecidableEq n]
    (ρ : G →* GL n O) :
    ∃ (W : Type (max v u)) (_ : AddCommGroup W) (_ : Module (ResidueField O) W)
      (_ : FiniteDimensional (ResidueField O) W) (φ : Representation (ResidueField O) G W),
      φ.IsSemisimpleRepresentation ∧ finrank (ResidueField O) W = Fintype.card n ∧
        ∀ g, (φ g).charpoly = ((ρ g : Matrix n n O).charpoly).map (residue O) := by
  obtain ⟨W, _, _, _, φ, hφ, hd, hc⟩ :=
    MetaMathlibExt.Semisimplification.exists_semisimple_charpoly_eq (residueRep ρ)
  exact ⟨W, _, _, _, φ, hφ, by rw [hd, Module.finrank_fintype_fun_eq_card], fun g => by
    rw [hc, charpoly_residueRep]⟩

end Matrix.GeneralLinearGroup
