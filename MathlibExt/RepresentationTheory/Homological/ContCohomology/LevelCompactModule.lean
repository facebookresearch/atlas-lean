/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RepresentationTheory.Continuous.TopRep
public import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Tactic

/-!
# Level-compact modules

Let `G` be a profinite group and `A` a discrete `G`-module, here a topological representation
`A : TopRep ℤ G` (with the discrete topology and a jointly continuous action, which the
definitions below do not need). Following the blueprint page "Level-compact modules", a
level-compact structure on `A` (`TopRep.LevelCompactStructure`) is, for each open subgroup `U` of
`G`, a compact (Hausdorff) group topology on the invariants `A^U` (`TopRep.LevelInvariants`, a copy
of `TopRep.subgroupInvariants` without the subspace topology from `A`), such that for all open
subgroups `U`, `V` and all `σ ∈ G` with `V ⊆ σ U σ⁻¹` the map `A^U → A^V`, `a ↦ σ a`
(`TopRep.LevelInvariants.conj`) is continuous.

In particular, for `V ⊆ U` the group `A^U` carries the subspace topology of `A^V`: the inclusion is
a closed embedding (`TopRep.LevelCompactStructure.isClosedEmbedding_inclusion`).

## Implementation notes

The invariants of a subgroup are `TopRep.subgroupInvariants`, an additive subgroup: Mathlib's
`(A.ρ.restrict H.subtype).invariants`, as an additive subgroup
(`TopRep.coe_subgroupInvariants_eq_invariants_restrict`). Its definition installs the
representation's own `ℤ`-module structure locally: without it, instance synthesis finds
`AddCommGroup.toIntModule` for the `ℤ`-module structure, which is not definitionally the
representation's own. Callers use `TopRep.mem_subgroupInvariants` and need no local instance.
-/

@[expose] public section

namespace TopRep

universe u v

variable {G : Type v} [Group G] (A : TopRep.{u} ℤ G)

/-- The invariants `A^H` of a subgroup `H` of `G`, as an additive subgroup of `A`: Mathlib's
invariants of the restriction of `A.ρ` to `H`, for the representation's own `ℤ`-module structure. -/
def subgroupInvariants (H : Subgroup G) : AddSubgroup A :=
  letI : Module ℤ A := A.hV2
  (A.ρ.restrict H.subtype).invariants.toAddSubgroup

lemma mem_subgroupInvariants {H : Subgroup G} (a : A) :
    a ∈ subgroupInvariants A H ↔ ∀ h ∈ H, A.ρ h a = a :=
  ⟨fun ha h hh ↦ ha ⟨h, hh⟩, fun ha h ↦ ha h h.2⟩

/-- `subgroupInvariants` is Mathlib's invariants of the restricted representation, for the
representation's own `ℤ`-module structure. -/
lemma coe_subgroupInvariants_eq_invariants_restrict (H : Subgroup G) :
    letI : Module ℤ A := A.hV2
    (subgroupInvariants A H : Set A) = (A.ρ.restrict H.subtype).invariants :=
  rfl

/-- The invariants are antitone in the subgroup. -/
lemma subgroupInvariants_anti {H K : Subgroup G} (hHK : H ≤ K) :
    subgroupInvariants A K ≤ subgroupInvariants A H := fun a ha ↦
  (mem_subgroupInvariants A a).2 fun h hh ↦ (mem_subgroupInvariants A a).1 ha h (hHK hh)

/-- For subgroups `U`, `V` and `σ ∈ G` with `V ⊆ σ U σ⁻¹`, the map `A^U → A^V`, `a ↦ σ a`. -/
def subgroupInvariantsConj {U V : Subgroup G} (σ : G)
    (hUV : V ≤ U.map (MulAut.conj σ).toMonoidHom) :
    subgroupInvariants A U →+ subgroupInvariants A V where
  toFun a := ⟨A.ρ σ a, (mem_subgroupInvariants A _).2 fun v hv ↦ by
    have key (g h : G) (x : A) : A.ρ g (A.ρ h x) = A.ρ (g * h) x := by simp [map_mul]
    obtain ⟨w, hw, rfl⟩ := Subgroup.mem_map.1 (hUV hv)
    rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, key, inv_mul_cancel_right, ← key,
      (mem_subgroupInvariants A _).1 a.2 w hw]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

lemma subgroupInvariantsConj_apply {U V : Subgroup G} (σ : G)
    (hUV : V ≤ U.map (MulAut.conj σ).toMonoidHom) (a : subgroupInvariants A U) :
    (subgroupInvariantsConj A σ hUV a : A) = A.ρ σ a := rfl

variable [TopologicalSpace G]

/-- The invariants `A^U` of an open subgroup `U`, as a type without a topology of its own. It
carries the topology of a level-compact structure (`LevelCompactStructure.topology`) rather than
the subspace topology from `A`. -/
def LevelInvariants (U : OpenSubgroup G) : Type u := subgroupInvariants A (U : Subgroup G)

instance (U : OpenSubgroup G) : AddCommGroup (LevelInvariants A U) :=
  inferInstanceAs (AddCommGroup (subgroupInvariants A (U : Subgroup G)))

/-- The map `σ : A^U → A^V`, `a ↦ σ a`, for open subgroups with `V ⊆ σ U σ⁻¹`. -/
def LevelInvariants.conj {U V : OpenSubgroup G} (σ : G)
    (hUV : (V : Subgroup G) ≤ (U : Subgroup G).map (MulAut.conj σ).toMonoidHom) :
    LevelInvariants A U →+ LevelInvariants A V :=
  subgroupInvariantsConj A σ hUV

/-- The inclusion `A^U → A^V` for open subgroups `V ⊆ U`. -/
def LevelInvariants.inclusion {U V : OpenSubgroup G} (hVU : (V : Subgroup G) ≤ U) :
    LevelInvariants A U →+ LevelInvariants A V :=
  AddSubgroup.inclusion (subgroupInvariants_anti A hVU)

/-- A level-compact structure on a discrete `G`-module `A`, as on the blueprint page
"Level-compact modules": for each open subgroup `U` of `G`, a compact group topology on the
invariants `A^U` (`LevelInvariants A U`; compact including Hausdorff), such that for all open
subgroups `U` and `V` and all `σ ∈ G` with `V ⊆ σ U σ⁻¹`, the map `σ : A^U → A^V`, `a ↦ σ a`,
is continuous. -/
structure LevelCompactStructure where
  /-- The topology on `A^U`. -/
  topology (U : OpenSubgroup G) : TopologicalSpace (LevelInvariants A U)
  isTopologicalAddGroup (U : OpenSubgroup G) :
    @IsTopologicalAddGroup (LevelInvariants A U) (topology U) _
  compactSpace (U : OpenSubgroup G) : @CompactSpace (LevelInvariants A U) (topology U)
  t2Space (U : OpenSubgroup G) : @T2Space (LevelInvariants A U) (topology U)
  continuous_conj (U V : OpenSubgroup G) (σ : G)
    (hUV : (V : Subgroup G) ≤ (U : Subgroup G).map (MulAut.conj σ).toMonoidHom) :
    @Continuous _ _ (topology U) (topology V) (LevelInvariants.conj A σ hUV)

variable {A}

/-- For open subgroups `V ⊆ U`, the inclusion `A^U → A^V` is a closed embedding for a
level-compact structure: `A^U` carries the subspace topology of `A^V`. -/
theorem LevelCompactStructure.isClosedEmbedding_inclusion (S : LevelCompactStructure A)
    {U V : OpenSubgroup G} (hVU : (V : Subgroup G) ≤ U) :
    letI := S.topology U
    letI := S.topology V
    Topology.IsClosedEmbedding (LevelInvariants.inclusion A hVU) := by
  let := S.topology U
  let := S.topology V
  have := S.compactSpace U
  have := S.t2Space V
  have hUV : (V : Subgroup G) ≤ (U : Subgroup G).map (MulAut.conj 1).toMonoidHom :=
    fun v hv ↦ Subgroup.mem_map.2 ⟨v, hVU hv, by simp⟩
  have hcont : Continuous (LevelInvariants.inclusion A hVU) := by
    convert S.continuous_conj U V 1 hUV using 1
    funext a
    apply Subtype.ext
    obtain ⟨x, hx⟩ := a
    change x = A.ρ 1 x
    simp
  exact hcont.isClosedEmbedding (AddSubgroup.inclusion_injective _)

end TopRep
