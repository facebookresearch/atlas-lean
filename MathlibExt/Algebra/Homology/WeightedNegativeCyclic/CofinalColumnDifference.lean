/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.CofinalColumnLimit
public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.ColumnDifference

/-!
# Degreewise sections after reindexing finite columns

Every arrow between finite-column widths has its zero-extension section on
degree modules. A functor on inverse-sequence indices therefore gives
degreewise sections of its successive bonding maps. The resulting product
difference is epimorphic.

An additive coefficient functor maps these same sections to sections. The
mapped tower difference is epimorphic without exactness or product
preservation of the coefficient functor, and without a homology splitting.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open MathlibExt.Algebra.Homology.GradedMixedCochainModels

universe u uD vD

namespace MathlibExt.Algebra.Homology.WeightedNegativeCyclic.CofinalColumnDifference

variable {R : Type u} [CommRing R] {G : GradedMixed R} {p : ℤ}
  (M : NegativeCyclicModel G p) (ι : ℕᵒᵖ ⥤ ℕᵒᵖ)

def degreeSections : SequentialDegreeSections (CofinalColumnLimit.tower M ι) :=
  fun q n => FiniteColumns.extendFinite G p q
    (leOfHom (ι.map (homOfLE (Nat.le_succ n)).op).unop)

@[reassoc]
theorem degreeSections_bonding (q : ℤ) (n : ℕ) :
    degreeSections M ι q n ≫
        ((CofinalColumnLimit.tower M ι).map (homOfLE (Nat.le_succ n)).op).f q = 𝟙 _ :=
  FiniteColumns.extendFinite_cut G p q
    (leOfHom (ι.map (homOfLE (Nat.le_succ n)).op).unop)

instance difference_epi : Epi (sequentialDifference (CofinalColumnLimit.tower M ι)) :=
  epi_sequentialDifference_of_degree_sections (CofinalColumnLimit.tower M ι)
    (degreeSections M ι) (degreeSections_bonding M ι)

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  (Φ : ModuleCat.{u} R ⥤ D) [Φ.Additive]

local notation "F" => Φ.mapHomologicalComplex (.up ℤ)

def mappedDegreeSections :
    SequentialDegreeSections (CofinalColumnLimit.tower M ι ⋙ F) :=
  fun q n => Φ.map (degreeSections M ι q n)

@[reassoc]
theorem mappedDegreeSections_bonding (q : ℤ) (n : ℕ) :
    mappedDegreeSections M ι Φ q n ≫
        ((CofinalColumnLimit.tower M ι ⋙ F).map (homOfLE (Nat.le_succ n)).op).f q = 𝟙 _ := by
  change Φ.map (degreeSections M ι q n) ≫ Φ.map _ = _
  rw [← Φ.map_comp, degreeSections_bonding, Φ.map_id]

variable [HasCountableProducts D] [HasCountableProducts (CochainComplex D ℤ)]

theorem mappedDifference_epi :
    Epi (sequentialDifference (CofinalColumnLimit.tower M ι ⋙ F)) :=
  epi_sequentialDifference_of_degree_sections (CofinalColumnLimit.tower M ι ⋙ F)
    (mappedDegreeSections M ι Φ) (mappedDegreeSections_bonding M ι Φ)

end MathlibExt.Algebra.Homology.WeightedNegativeCyclic.CofinalColumnDifference
