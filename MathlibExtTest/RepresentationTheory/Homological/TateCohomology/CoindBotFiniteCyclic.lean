/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.Homological.TateCohomology.CoindBotFiniteCyclic

open CategoryTheory Limits TateCohomology

universe u

variable {R G : Type u} [CommRing R] [Group G] [Fintype G] [IsCyclic G]

variable (B : Rep.{u} R (⊥ : Subgroup G))

example : IsZero (tateCohomology (Rep.coind (⊥ : Subgroup G).subtype B) 0) :=
  isZero_tateCohomology_coind_bot B 0

example : IsZero (tateCohomology (Rep.coind (⊥ : Subgroup G).subtype B) (-1)) :=
  isZero_tateCohomology_coind_bot B (-1)

example : IsZero (tateCohomology (Rep.coind (⊥ : Subgroup G).subtype B) 3) :=
  isZero_tateCohomology_coind_bot B 3

example : IsZero (tateCohomology (Rep.coind (⊥ : Subgroup G).subtype B) (-6)) :=
  isZero_tateCohomology_coind_bot B (-6)

example (V : Type u) [AddCommGroup V] [Module R V] (n : ℤ)
    (x : tateCohomology (Rep.coind (⊥ : Subgroup G).subtype (Rep.trivial R _ V)) n) : x = 0 :=
  ((ModuleCat.isZero_iff_subsingleton).1 (isZero_tateCohomology_coind_bot _ n)).elim x 0
