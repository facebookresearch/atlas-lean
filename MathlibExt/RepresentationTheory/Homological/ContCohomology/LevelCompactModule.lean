/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Index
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

When `V` has finite index in `U` and `G` is a topological group, the norm map
`N_{U/V} : A^V → A^U` (`TopRep.LevelInvariants.norm`) is continuous
(`TopRep.LevelCompactStructure.continuous_norm`).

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

-- `A.ρ g ∘ A.ρ h = A.ρ (g * h)`, applied to an element.
private lemma rho_mul_apply (g h : G) (x : A) : A.ρ g (A.ρ h x) = A.ρ (g * h) x := by
  simp [map_mul]

-- For `a ∈ A^V`, the element `σ a` depends only on the left coset of `σ ∈ U` modulo `V ∩ U`.
private lemma rho_out_smul_apply {U V : Subgroup G} {a : A} (ha : a ∈ subgroupInvariants A V)
    (x : U) (q : U ⧸ V.subgroupOf U) :
    A.ρ ((Quotient.out (x • q) : U) : G) a = A.ρ ((x : G) * (Quotient.out q : U)) a := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (V.subgroupOf U) (x * Quotient.out q)
  have hq : x • q = (QuotientGroup.mk (x * Quotient.out q) : U ⧸ V.subgroupOf U) := by
    nth_rewrite 1 [← QuotientGroup.out_eq' q]
    rfl
  rw [hq, hh, Subgroup.coe_mul, ← rho_mul_apply,
    (mem_subgroupInvariants A a).1 ha _ (Subgroup.mem_subgroupOf.1 h.2), Subgroup.coe_mul]

/-- The norm map `N_{U/V} : A^V → A^U`, `a ↦ ∑ σ a`, the sum over representatives `σ ∈ U` of the
left cosets of `V ∩ U` in `U` (Mathlib's `V.subgroupOf U`), for subgroups `U` and `V` of `G` such
that `V ∩ U` has finite index in `U`. For `V ⊆ U` it is the usual norm map from `A^V` to `A^U`. -/
noncomputable def subgroupInvariantsNorm (U V : Subgroup G) [(V.subgroupOf U).FiniteIndex] :
    subgroupInvariants A V →+ subgroupInvariants A U :=
  letI : Fintype (U ⧸ V.subgroupOf U) := Fintype.ofFinite _
  { toFun a := ⟨∑ q : U ⧸ V.subgroupOf U, A.ρ ((Quotient.out q : U) : G) a,
      (mem_subgroupInvariants A _).2 fun x hx ↦ by
        rw [map_sum]
        simp_rw [rho_mul_apply]
        conv_rhs => rw [← Equiv.sum_comp (MulAction.toPerm (⟨x, hx⟩ : U))]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [MulAction.toPerm_apply, rho_out_smul_apply A a.2]⟩
    map_zero' := Subtype.ext (by simp)
    map_add' a b := Subtype.ext (by simp [Finset.sum_add_distrib]) }

/-- The norm map is the sum of the translates of `a` by representatives of the left cosets. -/
lemma coe_subgroupInvariantsNorm (U V : Subgroup G) [(V.subgroupOf U).FiniteIndex]
    (a : subgroupInvariants A V) :
    letI : Fintype (U ⧸ V.subgroupOf U) := Fintype.ofFinite _
    (subgroupInvariantsNorm A U V a : A) =
      ∑ q : U ⧸ V.subgroupOf U, A.ρ ((Quotient.out q : U) : G) a :=
  rfl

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

/-- The norm map `N_{U/V} : A^V → A^U`, `a ↦ ∑ σ a` over representatives `σ` of the left cosets of
`V ∩ U` in `U`, for open subgroups `U` and `V` with `V ∩ U` of finite index in `U`
(`TopRep.subgroupInvariantsNorm`). -/
noncomputable def LevelInvariants.norm (U V : OpenSubgroup G)
    [((V : Subgroup G).subgroupOf U).FiniteIndex] :
    LevelInvariants A V →+ LevelInvariants A U :=
  subgroupInvariantsNorm A U V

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

/-- **The norm map of a level-compact module is continuous.** Let `G` be a topological group, `A`
a discrete `G`-module with a level-compact structure `S`, and `V ⊆ U` open subgroups of `G` with
`V` of finite index in `U`. Then the norm map `N_{U/V} : A^V → A^U`, `a ↦ ∑ σ a` over
representatives `σ` of the left cosets of `V` in `U`, is continuous for the topologies of `S`.

Source: J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., electronic
edition, version 2.3 (May 2020), <https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/>, Chapter I,
§9, the remark after Definition (1.9.10), p. 91, which states that for open subgroups `V ⊆ U` of a
profinite group the norm map from `A^V` to `A^U` of a level-compact module is continuous.

The finite-index hypothesis in place of profiniteness, and the proof (the norm, followed by the
closed embedding `A^U → A^W` for the open subgroup `W` of elements lying in every conjugate
`σ V σ⁻¹`, is a finite sum of the continuous maps `σ : A^V → A^W`), are derived here. -/
theorem LevelCompactStructure.continuous_norm [IsTopologicalGroup G]
    (S : LevelCompactStructure A) {U V : OpenSubgroup G} (hVU : (V : Subgroup G) ≤ U)
    [((V : Subgroup G).subgroupOf U).FiniteIndex] :
    letI := S.topology V
    letI := S.topology U
    Continuous (LevelInvariants.norm A U V) := by
  let Q := (U : Subgroup G) ⧸ (V : Subgroup G).subgroupOf U
  let : Fintype Q := Fintype.ofFinite Q
  let g : Q → G := fun q ↦ ((Quotient.out q : U) : G)
  have hcont (q : Q) : Continuous (MulAut.conj (g q)⁻¹).toMonoidHom := by
    have : ⇑(MulAut.conj (g q)⁻¹).toMonoidHom = fun y ↦ (g q)⁻¹ * y * g q := by
      funext y
      simp
    rw [this]
    fun_prop
  -- the open subgroup `W` of the elements lying in every conjugate `(g q) V (g q)⁻¹`
  let W : OpenSubgroup G :=
    { toSubgroup := ⨅ q, (V : Subgroup G).comap (MulAut.conj (g q)⁻¹).toMonoidHom
      isOpen' := by
        change IsOpen ((⨅ q, (V : Subgroup G).comap (MulAut.conj (g q)⁻¹).toMonoidHom :
          Subgroup G) : Set G)
        rw [Subgroup.coe_iInf]
        exact isOpen_iInter_of_finite fun q ↦ (V.comap _ (hcont q)).isOpen }
  have hW (q : Q) : (W : Subgroup G) ≤ (V : Subgroup G).map (MulAut.conj (g q)).toMonoidHom := by
    intro y hy
    have hy' := Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 hy q)
    refine Subgroup.mem_map.2 ⟨_, hy', ?_⟩
    simp [mul_assoc]
  have hWU : (W : Subgroup G) ≤ U := by
    intro y hy
    let q₀ : Q := QuotientGroup.mk 1
    have hy' := Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 hy q₀)
    have hh : g q₀ ∈ (U : Subgroup G) := (Quotient.out q₀ : U).2
    have hy'' : y = g q₀ * (MulAut.conj (g q₀)⁻¹).toMonoidHom y * (g q₀)⁻¹ := by
      simp [mul_assoc]
    rw [hy'']
    exact U.mul_mem (U.mul_mem hh (hVU hy')) (U.inv_mem hh)
  let := S.topology U
  let := S.topology V
  let := S.topology W
  have := S.isTopologicalAddGroup W
  rw [(S.isClosedEmbedding_inclusion hWU).isEmbedding.continuous_iff]
  have key : ⇑(LevelInvariants.inclusion A hWU) ∘ ⇑(LevelInvariants.norm A U V) =
      fun a ↦ ∑ q, LevelInvariants.conj A (g q) (hW q) a := by
    funext a
    apply Subtype.ext
    refine (coe_subgroupInvariantsNorm A U V a).trans ?_
    exact (AddSubgroup.val_finsetSum (subgroupInvariants A W)
      (fun q ↦ LevelInvariants.conj A (g q) (hW q) a) Finset.univ).symm
  rw [key]
  exact continuous_finsetSum _ fun q _ ↦ S.continuous_conj V W (g q) (hW q)

end TopRep
