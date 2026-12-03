/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.Homological.ContCohomology.DiscreteDivisible
import MathlibExt.RepresentationTheory.Homological.ContCohomology.LongExactSequence

/-!
# Discrete divisible representations and their Kummer sequences

The inclusion of the `m`-torsion is injective and equivariant and sends an element killed by `m`
to itself, the `m`-torsion of a discrete representation is discrete, the composite of the inclusion
with multiplication by `m` vanishes, and, for `m` in the allowed set, the Kummer sequence
of a discrete divisible representation satisfies `TopRep.ContShortExact`, which gives its
connecting map `H⁰(G, M) → H¹(G, M[m])` over a locally compact group.
-/

open CategoryTheory

universe v

namespace MathlibExtTest.DiscreteDivisible

-- Use the module structures that `M.ρ` and its restriction are linear for, as the module does.
attribute [local instance high] TopRep.hV2 Submodule.module

variable {G : Type v} [Group G] [TopologicalSpace G] (M : TopRep.{v} ℤ G) (m : ℕ)

example (y : M) (hy : m • y = 0) :
    (M.torsionByι m).hom
      ⟨y, (Submodule.mem_torsionBy_iff _ _).2 ((Nat.cast_smul_eq_nsmul ℤ m y).trans hy)⟩ = y :=
  rfl

example : M.torsionByι m ≫ (m • 𝟙 M) = 0 :=
  (M.kummerShortComplex m).zero

example (g : G) (y : M.torsionBy m) :
    (M.torsionByι m).hom ((M.torsionBy m).ρ g y) = M.ρ g ((M.torsionByι m).hom y) :=
  TopRep.hom_comm_apply (M.torsionByι m) g y

example : Function.Injective (M.torsionByι m).hom :=
  fun _ _ h => Subtype.val_injective h

example [DiscreteTopology M] : DiscreteTopology (M.torsionBy m) := inferInstance

variable [IsTopologicalGroup G] [DiscreteTopology M]

example [M.IsDiscreteDivisible {m | m ≠ 0}] (hm : m ≠ 0) :
    TopRep.ContShortExact (M.kummerShortComplex m) :=
  M.kummerShortComplex_contShortExact (𝓜 := {m | m ≠ 0}) hm

noncomputable example [LocallyCompactSpace G] [M.IsDiscreteDivisible {m | m ≠ 0}] (hm : m ≠ 0) :
    (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj (continuousCohomology 0 M) ⟶
      (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj (continuousCohomology 1 (M.torsionBy m)) :=
  ContinuousCohomology.δ (M.kummerShortComplex_contShortExact (𝓜 := {m | m ≠ 0}) hm) 0 1 rfl

end MathlibExtTest.DiscreteDivisible
