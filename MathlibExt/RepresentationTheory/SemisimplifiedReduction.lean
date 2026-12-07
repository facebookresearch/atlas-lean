/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.SemisimplificationCharpoly
public import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.StdRep
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The semisimplified reduction of an integral representation

For a commutative local ring `O`, with residue field `ResidueField O`, the reduction modulo the
maximal ideal of a representation `ρ : G →* GL n O` has a semisimplification whose characteristic
polynomials are the reductions of those of `ρ`
(`Matrix.GeneralLinearGroup.exists_isSemisimpleRepresentation_charpoly_eq_map`).
-/

@[expose] public section

open Module

universe u

namespace Matrix.GeneralLinearGroup

open IsLocalRing

universe v

/-- The reduction of `ρ : G →* GL n O` modulo the maximal ideal of the commutative local ring `O`:
the representation of `G` on `n → ResidueField O` given by
`(stdRep n (ResidueField O)).comp ((map (residue O)).comp ρ)`, so that `g` acts by
`v ↦ M_g *ᵥ v`, where `M_g` is the matrix `ρ g` with every entry reduced by `residue O`. -/
noncomputable def residueRep {O : Type u} [CommRing O] [IsLocalRing O] {G : Type*} [Group G]
    {n : Type v} [Fintype n] [DecidableEq n] (ρ : G →* GL n O) :
    Representation (ResidueField O) G (n → ResidueField O) :=
  (stdRep n (ResidueField O)).comp ((Matrix.GeneralLinearGroup.map (residue O)).comp ρ)

/-- For `ρ : G →* GL n O` over a commutative local ring `O` and `g : G`, the characteristic
polynomial of `residueRep ρ g` is the characteristic polynomial of the matrix `ρ g` with its
coefficients reduced by `residue O`. -/
theorem charpoly_residueRep {O : Type u} [CommRing O] [IsLocalRing O] {G : Type*} [Group G]
    {n : Type v} [Fintype n] [DecidableEq n] (ρ : G →* GL n O) (g : G) :
    (residueRep ρ g).charpoly = ((ρ g : Matrix n n O).charpoly).map (residue O) := by
  rw [← Matrix.charpoly_map]
  exact Matrix.charpoly_toLin' _

/-- **The semisimplified reduction of an integral representation.** Let `O` be a commutative local
ring with residue field `ResidueField O`, `G` a group, `n` a finite type and `ρ : G →* GL n O`.
Then there are a finite-dimensional `ResidueField O`-vector space `W` of dimension the cardinality
of `n` and a semisimple representation `φ` of `G` on `W` such that, for every `g ∈ G`, the
characteristic polynomial of `φ g` is the characteristic polynomial of the matrix `ρ g` with its
coefficients reduced by `residue O`. Here `φ` is a semisimplification of `residueRep ρ`. -/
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
