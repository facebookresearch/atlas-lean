/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.FundamentalGroupoid.SimplyConnectedProd
public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Topology.Homotopy.Lifting

import Mathlib.Algebra.Group.Ext

/-!
# Group structures on simply connected coverings of Lie groups

Let `π : M → G` be a covering map onto a topological group `G`, with `M` simply connected and
locally path-connected, and let `e₀ ∈ M` lie over the identity of `G`. Lifting the multiplication
and the inversion of `G` through `π` gives a group structure on `M` with identity `e₀`, for which
`M` is a topological group and `π` is a group homomorphism; it is the only group structure on `M`
with continuous multiplication, identity `e₀` and `π` a homomorphism. When `π` is moreover a `C^n`
local diffeomorphism and `G` a `C^n` Lie group, `M` is a `C^n` Lie group. Moreover, if
`π₁ : M₁ →* G` and `π₂ : M₂ →* G` are covering homomorphisms and `C^n` local diffeomorphisms from
simply connected, locally path-connected topological groups, there is a unique isomorphism
`Φ : M₁ ≃* M₂` with `π₂ ∘ Φ = π₁` among those that are `C^n` diffeomorphisms.

## Main definitions

* `IsCoveringMap.liftMul`, `IsCoveringMap.liftInv`: the lifts of the multiplication and the
  inversion of `G`.
* `IsCoveringMap.coveringGroup`: the induced group structure on `M`.
* `IsCoveringMap.coveringMonoidHom`: `π` as a group homomorphism for this structure.

## Main results

* `IsLocalDiffeomorph.contMDiff_of_comp`: a continuous map into the source of a local
  diffeomorphism is `C^n` when its composite with the local diffeomorphism is.
* `IsCoveringMap.isTopologicalGroup_coveringGroup`, `IsCoveringMap.coveringGroup_unique`: the
  induced structure is a topological group structure, and the only group structure with continuous
  multiplication and identity `e₀` for which `π` is a homomorphism.
* `IsCoveringMap.lieGroup_coveringGroup`: the induced structure is a Lie group structure.
* `IsCoveringMap.existsUnique_mulEquiv`: uniqueness of simply connected covering groups.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Theorem 7.7, in the form: a simply
  connected smooth covering of a Lie group carries a Lie group structure for which the covering
  map is a homomorphism (this form assumes the covering is given); and Theorem 7.9, for
  topological groups carrying charted-space structures in place of Lie groups (the uniqueness of
  `Φ` is added).
  Smooth covering maps are represented as covering maps that are local diffeomorphisms, and
  local path-connectedness, automatic for real manifolds
  (`ChartedSpace.locallyPathConnectedSpace`), is assumed.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Filter Topology
open scoped Manifold ContDiff

section Smoothness

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' H'} {K : ModelWithCorners 𝕜 E'' H''}
  {M N P : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N]
  [ChartedSpace H' N] [TopologicalSpace P] [ChartedSpace H'' P] {n : ℕ∞ω}

/-- **Continuous lifts through a local diffeomorphism are smooth.** Let `π : N → P` be a `C^n`
local diffeomorphism and `F : M → N` a continuous map. If `π ∘ F` is `C^n`, then `F` is `C^n`. -/
theorem IsLocalDiffeomorph.contMDiff_of_comp {π : N → P} {F : M → N}
    (hπ : IsLocalDiffeomorph J K n π) (hF : Continuous F) (h : ContMDiff I K n (π ∘ F)) :
    ContMDiff I J n F := by
  intro x
  have hx := hπ (F x)
  have hev : F =ᶠ[𝓝 x] hx.localInverse ∘ (π ∘ F) :=
    ((hF.tendsto x).eventually hx.localInverse_eventuallyEq_left).mono fun _ hy ↦ hy.symm
  exact (hx.contMDiffAt_localInverse.comp x (h x)).congr_of_eventuallyEq hev

end Smoothness

namespace IsCoveringMap

section Topological

variable {M G : Type*} [TopologicalSpace M] [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [SimplyConnectedSpace M] [LocallyPathConnectedSpace M] {π : M → G}

/-- The lift through a covering map `π : M → G` of the multiplication of `G`, as a continuous map
`M × M → M` sending `(e₀, e₀)` to `e₀`, for `M` simply connected and locally path-connected and
`e₀` a point over the identity. -/
noncomputable def liftMul (hπ : IsCoveringMap π) (e₀ : M) (he₀ : π e₀ = 1) : C(M × M, M) :=
  (hπ.existsUnique_continuousMap_lifts
    ⟨fun p : M × M ↦ π p.1 * π p.2,
      (hπ.continuous.comp continuous_fst).mul (hπ.continuous.comp continuous_snd)⟩
    (e₀, e₀) e₀ (by simp [he₀])).exists.choose

/-- The lift through a covering map `π : M → G` of the inversion of `G`, as a continuous map
`M → M` fixing `e₀`, for `M` simply connected and locally path-connected and `e₀` a point over
the identity. -/
noncomputable def liftInv (hπ : IsCoveringMap π) (e₀ : M) (he₀ : π e₀ = 1) : C(M, M) :=
  (hπ.existsUnique_continuousMap_lifts ⟨fun x : M ↦ (π x)⁻¹, hπ.continuous.inv⟩ e₀ e₀
    (by simp [he₀])).exists.choose

variable (hπ : IsCoveringMap π) {e₀ : M} (he₀ : π e₀ = 1)

/-- The lifted multiplication sends `(e₀, e₀)` to `e₀`. -/
theorem liftMul_self : hπ.liftMul e₀ he₀ (e₀, e₀) = e₀ :=
  (hπ.existsUnique_continuousMap_lifts
    ⟨fun p : M × M ↦ π p.1 * π p.2,
      (hπ.continuous.comp continuous_fst).mul (hπ.continuous.comp continuous_snd)⟩
    (e₀, e₀) e₀ (by simp [he₀])).exists.choose_spec.1

/-- The lifted multiplication lies over the multiplication of `G`: `π (x ⋆ y) = π x * π y`. -/
theorem map_liftMul (x y : M) : π (hπ.liftMul e₀ he₀ (x, y)) = π x * π y :=
  congrFun (hπ.existsUnique_continuousMap_lifts
    ⟨fun p : M × M ↦ π p.1 * π p.2,
      (hπ.continuous.comp continuous_fst).mul (hπ.continuous.comp continuous_snd)⟩
    (e₀, e₀) e₀ (by simp [he₀])).exists.choose_spec.2 (x, y)

/-- The lifted inversion fixes `e₀`. -/
theorem liftInv_self : hπ.liftInv e₀ he₀ e₀ = e₀ :=
  (hπ.existsUnique_continuousMap_lifts ⟨fun x : M ↦ (π x)⁻¹, hπ.continuous.inv⟩ e₀ e₀
    (by simp [he₀])).exists.choose_spec.1

/-- The lifted inversion lies over the inversion of `G`: `π (x⁻¹) = (π x)⁻¹`. -/
theorem map_liftInv (x : M) : π (hπ.liftInv e₀ he₀ x) = (π x)⁻¹ :=
  congrFun (hπ.existsUnique_continuousMap_lifts ⟨fun x : M ↦ (π x)⁻¹, hπ.continuous.inv⟩ e₀ e₀
    (by simp [he₀])).exists.choose_spec.2 x

/-- The lifted multiplication is associative. -/
theorem liftMul_assoc (a b c : M) :
    hπ.liftMul e₀ he₀ (hπ.liftMul e₀ he₀ (a, b), c) =
      hπ.liftMul e₀ he₀ (a, hπ.liftMul e₀ he₀ (b, c)) := by
  have hm := (hπ.liftMul e₀ he₀).continuous
  have key := hπ.eq_of_comp_eq
    (g₁ := fun p : M × M × M ↦ hπ.liftMul e₀ he₀ (hπ.liftMul e₀ he₀ (p.1, p.2.1), p.2.2))
    (g₂ := fun p : M × M × M ↦ hπ.liftMul e₀ he₀ (p.1, hπ.liftMul e₀ he₀ (p.2.1, p.2.2)))
    (by fun_prop) (by fun_prop)
    (funext fun p ↦ by simp only [Function.comp_apply, map_liftMul, mul_assoc])
    (e₀, e₀, e₀) (by simp only [liftMul_self])
  exact congrFun key (a, b, c)

/-- The point `e₀` is a left identity for the lifted multiplication. -/
theorem liftMul_self_left (a : M) : hπ.liftMul e₀ he₀ (e₀, a) = a := by
  have hm := (hπ.liftMul e₀ he₀).continuous
  have key := hπ.eq_of_comp_eq (g₁ := fun x ↦ hπ.liftMul e₀ he₀ (e₀, x)) (g₂ := id)
    (by fun_prop) continuous_id
    (funext fun x ↦ by simp only [Function.comp_apply, map_liftMul, he₀, one_mul, id])
    e₀ (liftMul_self hπ he₀)
  exact congrFun key a

/-- The lifted inversion gives left inverses for the lifted multiplication. -/
theorem liftMul_liftInv_left (a : M) :
    hπ.liftMul e₀ he₀ (hπ.liftInv e₀ he₀ a, a) = e₀ := by
  have hm := (hπ.liftMul e₀ he₀).continuous
  have hi := (hπ.liftInv e₀ he₀).continuous
  have key := hπ.eq_of_comp_eq (g₁ := fun x ↦ hπ.liftMul e₀ he₀ (hπ.liftInv e₀ he₀ x, x))
    (g₂ := fun _ ↦ e₀) (by fun_prop) continuous_const
    (funext fun x ↦ by
      simp only [Function.comp_apply, map_liftMul, map_liftInv, inv_mul_cancel, he₀])
    e₀ (by simp only [liftInv_self, liftMul_self])
  exact congrFun key a

/-- **The group structure on a simply connected covering of a topological group.** Let `G` be a
topological group, `π : M → G` a covering map with `M` simply connected and locally
path-connected, and `e₀ ∈ M` a point with `π e₀ = 1`. This is the group structure on `M` whose
multiplication and inversion are the lifts `IsCoveringMap.liftMul` and `IsCoveringMap.liftInv` of
those of `G`, and whose identity is `e₀`. -/
noncomputable abbrev coveringGroup (e₀ : M) (he₀ : π e₀ = 1) : Group M :=
  letI : Mul M := ⟨fun x y ↦ hπ.liftMul e₀ he₀ (x, y)⟩
  letI : One M := ⟨e₀⟩
  letI : Inv M := ⟨hπ.liftInv e₀ he₀⟩
  Group.ofLeftAxioms (hπ.liftMul_assoc he₀) (hπ.liftMul_self_left he₀)
    (hπ.liftMul_liftInv_left he₀)

/-- The identity of the covering group is `e₀`. -/
theorem one_coveringGroup : letI := hπ.coveringGroup e₀ he₀; (1 : M) = e₀ := rfl

/-- The multiplication of the covering group is the lifted multiplication. -/
theorem mul_coveringGroup (x y : M) :
    letI := hπ.coveringGroup e₀ he₀; x * y = hπ.liftMul e₀ he₀ (x, y) := rfl

/-- The inversion of the covering group is the lifted inversion. -/
theorem inv_coveringGroup (x : M) :
    letI := hπ.coveringGroup e₀ he₀; x⁻¹ = hπ.liftInv e₀ he₀ x := rfl

/-- The covering map `π`, as a group homomorphism from the covering group of
`IsCoveringMap.coveringGroup` to `G`. -/
noncomputable def coveringMonoidHom (e₀ : M) (he₀ : π e₀ = 1) :
    letI := hπ.coveringGroup e₀ he₀; M →* G :=
  letI := hπ.coveringGroup e₀ he₀
  { toFun := π
    map_one' := he₀
    map_mul' := fun x y ↦ hπ.map_liftMul he₀ x y }

/-- The underlying function of `IsCoveringMap.coveringMonoidHom` is the covering map. -/
@[simp]
theorem coe_coveringMonoidHom : ⇑(hπ.coveringMonoidHom e₀ he₀) = π := rfl

/-- **The covering group is a topological group.** Let `G` be a topological group, `π : M → G` a
covering map with `M` simply connected and locally path-connected, and `e₀ ∈ M` a point over the
identity. With the group structure `IsCoveringMap.coveringGroup`, `M` is a topological group. -/
theorem isTopologicalGroup_coveringGroup :
    letI := hπ.coveringGroup e₀ he₀; IsTopologicalGroup M :=
  letI := hπ.coveringGroup e₀ he₀
  { continuous_mul := (hπ.liftMul e₀ he₀).continuous
    continuous_inv := (hπ.liftInv e₀ he₀).continuous }

/-- **The covering group structure is unique.** Let `G` be a topological group, `π : M → G` a
covering map with `M` simply connected and locally path-connected, and `e₀ ∈ M` a point over the
identity. Any group structure on `M` with continuous multiplication and identity `e₀`, for which
`π` is a homomorphism, is the structure `IsCoveringMap.coveringGroup`. -/
theorem coveringGroup_unique (inst : Group M) [ContinuousMul M] (h1 : (1 : M) = e₀)
    (hmul : ∀ x y : M, π (x * y) = π x * π y) : inst = hπ.coveringGroup e₀ he₀ := by
  have hm := (hπ.liftMul e₀ he₀).continuous
  have key := hπ.eq_of_comp_eq (g₁ := fun p : M × M ↦ p.1 * p.2)
    (g₂ := fun p : M × M ↦ hπ.liftMul e₀ he₀ p) continuous_mul hm
    (funext fun p ↦ by simp only [Function.comp_apply, hmul, map_liftMul])
    (e₀, e₀) (by
      change e₀ * e₀ = hπ.liftMul e₀ he₀ (e₀, e₀)
      rw [liftMul_self, ← h1, mul_one])
  refine Group.ext ?_
  funext x y
  exact congrFun key (x, y)

end Topological

section Smooth

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}

/-- **A simply connected smooth covering of a Lie group is a Lie group.** Let `G` be a `C^n` Lie
group modelled on `I`, with the topological group structure every Lie group has, and let
`π : M → G` be a covering map and a `C^n` local diffeomorphism, where `M` is a `C^n` manifold
modelled on `I` that is simply connected and locally path-connected. For any `e₀ ∈ M` with
`π e₀ = 1`, the group structure `IsCoveringMap.coveringGroup` (with identity `e₀`, for which `π`
is a homomorphism) makes `M` a `C^n` Lie group. -/
theorem lieGroup_coveringGroup {M G : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I n M] [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
    [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I n G] [IsTopologicalGroup G]
    {π : M → G} (hπ : IsCoveringMap π) (hloc : IsLocalDiffeomorph I I n π) {e₀ : M}
    (he₀ : π e₀ = 1) :
    letI := hπ.coveringGroup e₀ he₀; LieGroup I n M := by
  let := hπ.coveringGroup e₀ he₀
  have hmul : ContMDiff (I.prod I) I n (hπ.liftMul e₀ he₀) := by
    refine hloc.contMDiff_of_comp (hπ.liftMul e₀ he₀).continuous ?_
    refine ((contMDiff_mul I n).comp (hloc.contMDiff.prodMap hloc.contMDiff)).congr fun p ↦ ?_
    exact hπ.map_liftMul he₀ p.1 p.2
  have hinv : ContMDiff I I n (hπ.liftInv e₀ he₀) := by
    refine hloc.contMDiff_of_comp (hπ.liftInv e₀ he₀).continuous ?_
    refine ((contMDiff_inv I n).comp hloc.contMDiff).congr fun x ↦ ?_
    exact hπ.map_liftInv he₀ x
  exact { contMDiff_mul := hmul, contMDiff_inv := hinv }

/-- **Uniqueness of simply connected covering groups.** Let `M₁`, `M₂` and `G` be groups carrying
charted-space structures modelled on `I`, with `M₁` and `M₂` topological groups that are simply
connected and locally path-connected, and let `π₁ : M₁ →* G` and `π₂ : M₂ →* G` be homomorphisms
that are covering maps and `C^n` local diffeomorphisms. Then there is a unique group isomorphism
`Φ : M₁ ≃* M₂` that is a `C^n` diffeomorphism (both `Φ` and its inverse are `C^n`) and satisfies
`π₂ ∘ Φ = π₁`. -/
theorem existsUnique_mulEquiv {M₁ M₂ G : Type*} [TopologicalSpace M₁] [ChartedSpace H M₁]
    [Group M₁] [IsTopologicalGroup M₁] [SimplyConnectedSpace M₁] [LocallyPathConnectedSpace M₁]
    [TopologicalSpace M₂] [ChartedSpace H M₂] [Group M₂] [IsTopologicalGroup M₂]
    [SimplyConnectedSpace M₂] [LocallyPathConnectedSpace M₂]
    [TopologicalSpace G] [ChartedSpace H G] [Group G]
    (π₁ : M₁ →* G) (π₂ : M₂ →* G) (h₁ : IsCoveringMap π₁) (h₂ : IsCoveringMap π₂)
    (hl₁ : IsLocalDiffeomorph I I n π₁) (hl₂ : IsLocalDiffeomorph I I n π₂) :
    ∃! Φ : M₁ ≃* M₂, ContMDiff I I n Φ ∧ ContMDiff I I n Φ.symm ∧ π₂ ∘ Φ = π₁ := by
  obtain ⟨Φ, ⟨hΦ1, hΦ⟩, -⟩ := h₂.existsUnique_continuousMap_lifts ⟨π₁, h₁.continuous⟩ 1 1
    (by simp)
  obtain ⟨Ψ, ⟨hΨ1, hΨ⟩, -⟩ := h₁.existsUnique_continuousMap_lifts ⟨π₂, h₂.continuous⟩ 1 1
    (by simp)
  have hΦx : ∀ x, π₂ (Φ x) = π₁ x := fun x ↦ congrFun hΦ x
  have hΨx : ∀ y, π₁ (Ψ y) = π₂ y := fun y ↦ congrFun hΨ y
  have hΦΨ : ⇑Φ ∘ ⇑Ψ = id := h₂.eq_of_comp_eq (Φ.continuous.comp Ψ.continuous) continuous_id
    (funext fun y ↦ by simp only [Function.comp_apply, hΦx, hΨx, id]) 1
    (by simp only [Function.comp_apply, hΨ1, hΦ1, id])
  have hΨΦ : ⇑Ψ ∘ ⇑Φ = id := h₁.eq_of_comp_eq (Ψ.continuous.comp Φ.continuous) continuous_id
    (funext fun x ↦ by simp only [Function.comp_apply, hΨx, hΦx, id]) 1
    (by simp only [Function.comp_apply, hΨ1, hΦ1, id])
  have hmul : ∀ a b, Φ (a * b) = Φ a * Φ b := by
    have key := h₂.eq_of_comp_eq (g₁ := fun p : M₁ × M₁ ↦ Φ (p.1 * p.2))
      (g₂ := fun p : M₁ × M₁ ↦ Φ p.1 * Φ p.2) (by fun_prop) (by fun_prop)
      (funext fun p ↦ by simp only [Function.comp_apply, hΦx, map_mul])
      (1, 1) (by simp only [mul_one, hΦ1])
    exact fun a b ↦ congrFun key (a, b)
  let e : M₁ ≃* M₂ :=
    { toFun := Φ
      invFun := Ψ
      left_inv := fun x ↦ congrFun hΨΦ x
      right_inv := fun y ↦ congrFun hΦΨ y
      map_mul' := hmul }
  refine ⟨e, ⟨hl₂.contMDiff_of_comp Φ.continuous (hΦ ▸ hl₁.contMDiff),
    hl₁.contMDiff_of_comp Ψ.continuous (hΨ ▸ hl₂.contMDiff), hΦ⟩, ?_⟩
  rintro e' ⟨he', -, he'π⟩
  ext x
  refine congrFun (h₂.eq_of_comp_eq he'.continuous Φ.continuous (he'π.trans hΦ.symm) 1 ?_) x
  simp only [map_one, hΦ1]

end Smooth

end IsCoveringMap
