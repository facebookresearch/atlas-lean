/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Torsion.Basic
public import MathlibExt.RepresentationTheory.Homological.ContCohomology.ContShortExactDiscrete

/-! # Discrete divisible representations and their Kummer sequences

Let `G` be a topological group and `M` a topological representation of `G` over `ℤ` whose carrier
has the discrete topology. `TopRep.IsDiscreteDivisible M 𝓜` says that, for every `y : M`, its
stabilizer `{g : G | M.ρ g y = y}` is open, and that multiplication by every `m ∈ 𝓜` is surjective
on `M`.

For a natural number `m`, `M.torsionBy m` is the `m`-torsion submodule `Submodule.torsionBy ℤ M m`,
with the restricted action of `G` and the subspace topology, and `M.torsionByι m` is its inclusion
into `M`. The Kummer sequence `M.kummerShortComplex m` is the short complex `0 → M[m] → M → M → 0`
formed by this inclusion and by `m • 𝟙 M`. For `m ∈ 𝓜` it satisfies `TopRep.ContShortExact`
(`TopRep.kummerShortComplex_contShortExact`), the condition under which the continuous cochains of
a short complex over a locally compact group form a short exact sequence, so that it has a long
exact sequence of continuous cohomology.

The points of an elliptic curve over an algebraic closure of a field `K`, as a representation of
the absolute Galois group of `K`, form such a representation for `𝓜 = {m | m ≠ 0}`. The class
records the facts about them that the Kummer sequence uses, as in Milne, *Arithmetic Duality
Theorems*, 2nd ed., Lemma I.6.1, p. 73, which proves the Kummer sequence of `A(K_S)` exact for `m`
a unit in `R_{K,S}`, the case of a proper subset `𝓜`, and the proof of Proposition I.6.4, p. 75.

## Implementation notes

The `ℤ`-module structure of an object of `TopRep ℤ G` is its own field `TopRep.hV2`, which is not
definitionally the structure `AddCommGroup.toIntModule` that every additive group carries. This
file gives `TopRep.hV2` and the module structure `Submodule.module` of a submodule a high local
priority, so that the torsion submodule, the restricted action and the inclusion are all built
with the module structure that `M.ρ` is linear for.
-/

@[expose] public section

open CategoryTheory ContRepresentation

universe v w

namespace TopRep

-- Use the module structures that `M.ρ` and its restriction are linear for.
attribute [local instance high] TopRep.hV2 Submodule.module

variable {G : Type v} [Group G] [TopologicalSpace G]

/-- A topological representation `M` of `G` over `ℤ`, whose carrier has the discrete topology, is
discrete divisible for a set `𝓜` of natural numbers when, for every `y : M`, its stabilizer
`{g : G | M.ρ g y = y}` is open, and multiplication by every `m ∈ 𝓜` is surjective on `M`. -/
class IsDiscreteDivisible (M : TopRep.{w} ℤ G) [DiscreteTopology M] (𝓜 : Set ℕ) : Prop where
  /-- For every `y : M`, its stabilizer `{g : G | M.ρ g y = y}` is open. -/
  isOpen_setOf_ρ_eq : ∀ y : M, IsOpen {g : G | M.ρ g y = y}
  /-- Multiplication by every `m ∈ 𝓜` is surjective on `M`. -/
  nsmul_surjective : ∀ m ∈ 𝓜, Function.Surjective fun y : M => m • y

variable (M : TopRep.{w} ℤ G) (m : ℕ)

omit [TopologicalSpace G] in
/-- An element `y` of `M` lies in the carrier of `M.torsionBy m`, the `m`-torsion submodule taken
for the module structure `M.ρ` is linear for (which this file fixes), if and only if `m • y = 0`.
Use it to build or destruct elements of `M.torsionBy m` without overriding instances; a submodule
written as `Submodule.torsionBy ℤ M m` outside this file elaborates with `AddCommGroup.toIntModule`
instead, and is a different submodule. -/
theorem mem_torsionBy_iff_nsmul_eq_zero {y : M} :
    y ∈ Submodule.torsionBy ℤ M (m : ℤ) ↔ m • y = 0 := by
  rw [Submodule.mem_torsionBy_iff, Nat.cast_smul_eq_nsmul ℤ]

/-- The restriction of the action `M.ρ` of `G` to the `m`-torsion submodule
`Submodule.torsionBy ℤ M m` of `M`, with the subspace topology, as a continuous representation of
`G` over `ℤ`. -/
noncomputable def torsionByρ : ContRepresentation ℤ G (Submodule.torsionBy ℤ M (m : ℤ)) :=
  ContRepresentation.ofMonoidHom
    { toFun g := ((M.ρ g).comp (Submodule.torsionBy ℤ M (m : ℤ)).subtypeL).codRestrict _
        fun y => (Submodule.mem_torsionBy_iff _ _).2 (((M.ρ g).map_smul (m : ℤ) y.1).symm.trans
          ((congrArg (M.ρ g) ((Submodule.mem_torsionBy_iff _ _).1 y.2)).trans (map_zero _)))
      map_one' := DFunLike.ext _ _ fun y =>
        Subtype.ext (DFunLike.congr_fun (map_one M.ρ) y.1)
      map_mul' g h := DFunLike.ext _ _ fun y =>
        Subtype.ext (DFunLike.congr_fun (map_mul M.ρ g h) y.1) }

omit [TopologicalSpace G] in
-- The action on the `m`-torsion is the action of `M`.
@[simp]
theorem coe_torsionByρ_apply (g : G) (y : Submodule.torsionBy ℤ M (m : ℤ)) :
    ((M.torsionByρ m g y : Submodule.torsionBy ℤ M (m : ℤ)) : M) = M.ρ g y :=
  rfl

/-- The `m`-torsion `M[m]` of a topological representation `M` of `G` over `ℤ`: the submodule
`Submodule.torsionBy ℤ M m` with the subspace topology, on which `G` acts by the restriction of
`M.ρ` (`TopRep.torsionByρ`). -/
noncomputable abbrev torsionBy : TopRep.{w} ℤ G :=
  TopRep.of (M.torsionByρ m)

-- The `m`-torsion of a discrete representation is discrete.
instance [DiscreteTopology M] : DiscreteTopology (M.torsionBy m) :=
  inferInstanceAs (DiscreteTopology (Submodule.torsionBy ℤ M (m : ℤ)))

/-- The inclusion `M[m] ⟶ M` of the `m`-torsion `M.torsionBy m` into `M`, as a morphism of
topological representations of `G` over `ℤ`. -/
noncomputable def torsionByι : M.torsionBy m ⟶ M :=
  ConcreteCategory.ofHom (C := TopRep.{w} ℤ G)
    ⟨(Submodule.torsionBy ℤ M (m : ℤ)).subtypeL, fun _ => DFunLike.ext _ _ fun _ => rfl⟩

omit [TopologicalSpace G] in
-- The inclusion sends an `m`-torsion element to itself.
@[simp]
theorem torsionByι_apply (y : M.torsionBy m) :
    (M.torsionByι m).hom y = ((y : Submodule.torsionBy ℤ M (m : ℤ)) : M) :=
  rfl

/-- The Kummer sequence `0 → M[m] → M → M → 0` of a topological representation `M` of `G` over
`ℤ` and a natural number `m`, as a short complex: its first map is the inclusion
`M.torsionByι m` of the `m`-torsion and its second map is multiplication by `m`, `m • 𝟙 M`. -/
noncomputable def kummerShortComplex : ShortComplex (TopRep.{w} ℤ G) :=
  ShortComplex.mk (M.torsionByι m) (m • 𝟙 M)
    (TopRep.hom_ext (ContIntertwiningMap.ext (DFunLike.ext _ _ fun y =>
      show m • ((y : Submodule.torsionBy ℤ M (m : ℤ)) : M) = 0 from
        (Nat.cast_smul_eq_nsmul ℤ m (y : M)).symm.trans
          ((Submodule.mem_torsionBy_iff _ _).1 y.2))))

/-- Let `G` be a topological group, let `M` be a topological representation of `G` over `ℤ` whose
carrier has the discrete topology and which is discrete divisible for a set `𝓜` of natural
numbers, and let `m ∈ 𝓜`. Then the Kummer sequence `0 → M[m] → M → M → 0`,
`M.kummerShortComplex m`, satisfies `TopRep.ContShortExact`: the inclusion `M[m] → M` is a
topological embedding, its image is the kernel of multiplication by `m`, multiplication by `m`
has a continuous right inverse `M → M` as a map of spaces (not necessarily additive or
equivariant), and the action `G × M → M` of `G` on `M` is jointly continuous. -/
theorem kummerShortComplex_contShortExact [IsTopologicalGroup G] [DiscreteTopology M]
    {𝓜 : Set ℕ} [M.IsDiscreteDivisible 𝓜] {m : ℕ} (hm : m ∈ 𝓜) :
    ContShortExact (M.kummerShortComplex m) := by
  have : DiscreteTopology (M.kummerShortComplex m).X₁ :=
    inferInstanceAs (DiscreteTopology (M.torsionBy m))
  have : DiscreteTopology (M.kummerShortComplex m).X₂ := inferInstanceAs (DiscreteTopology M)
  have : DiscreteTopology (M.kummerShortComplex m).X₃ := inferInstanceAs (DiscreteTopology M)
  refine ContShortExact.of_discrete ?_ ?_ ?_ ?_
  · exact fun _ _ h => Subtype.val_injective h
  · intro y hy
    exact ⟨⟨y, (M.mem_torsionBy_iff_nsmul_eq_zero m).2 hy⟩, rfl⟩
  · exact IsDiscreteDivisible.nsmul_surjective (M := M) (𝓜 := 𝓜) m hm
  · exact IsDiscreteDivisible.isOpen_setOf_ρ_eq (M := M) 𝓜

end TopRep
