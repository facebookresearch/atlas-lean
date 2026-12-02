/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# The normal form of an orthogonal transformation

Let `T` be a linear isometry of a finite-dimensional real inner product space `V`. We show that
`V` is the supremum of finitely many pairwise orthogonal `T`-invariant subspaces, each of one of
two kinds: a line on which `T v = v` for all `v` or `T v = -v` for all `v`; or a plane spanned by
orthonormal vectors `e₁`, `e₂` with `T e₁ = cos θ • e₁ + sin θ • e₂` and
`T e₂ = -sin θ • e₁ + cos θ • e₂` for some `0 < θ < π`.
In matrix terms, every real orthogonal matrix is orthogonally conjugate to a block-diagonal matrix
with diagonal blocks `1`, `-1` and `2 × 2` rotation matrices; this matrix form is not stated here,
nor is any ordering of the angles.

For `U = ⊥` we take the empty family. On a nonzero `T`-invariant subspace `U`, the map `T + T⁻¹`
is symmetric, and we take a unit eigenvector `v` of it. Then `T (T v)` is a combination of `v` and
`T v`, so `span {v, T v}` is invariant; it is a block of the first kind if `T v = ± v`, and
otherwise, after Gram–Schmidt on `v, T v`, a block of the second kind. Its orthogonal complement
in `U` is again invariant and of smaller dimension, which gives an induction on `finrank ℝ U`.

## Main definitions

* `LinearIsometryEquiv.IsRotationBlock T W`: `Set.MapsTo T W W`, and `W` is either a line on
  which `T = ε • id` with `ε = ± 1`, or the span of orthonormal vectors `e₁`, `e₂` with
  `T e₁ = cos θ • e₁ + sin θ • e₂` and `T e₂ = -sin θ • e₁ + cos θ • e₂` for some `θ ∈ (0, π)`.

## Main results

* `LinearIsometryEquiv.exists_isRotationBlock_of_mapsTo`: every `T`-invariant subspace is the
  supremum of finitely many pairwise orthogonal rotation blocks of `T`.
* `LinearIsometryEquiv.exists_isRotationBlock`: the whole space is.

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, Graduate Texts in Mathematics 149,
  Springer, §5.4.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Module Submodule
open scoped InnerProductSpace RealInnerProductSpace

namespace LinearIsometryEquiv

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A *rotation block* of a surjective linear isometry `T` of a real inner product space onto
itself is a subspace `W` with `Set.MapsTo T W W` such that either `finrank ℝ W = 1` and
`T w = ε • w` for all `w ∈ W`, for some `ε = 1` or `ε = -1`; or `W = span ℝ {e₁, e₂}` for
vectors `e₁`, `e₂` with `‖e₁‖ = ‖e₂‖ = 1` and `⟪e₁, e₂⟫ = 0`, such that
`T e₁ = cos θ • e₁ + sin θ • e₂` and `T e₂ = -sin θ • e₁ + cos θ • e₂` for some `0 < θ < π`. -/
def IsRotationBlock (T : V ≃ₗᵢ[ℝ] V) (W : Submodule ℝ V) : Prop :=
  Set.MapsTo T W W ∧
    ((finrank ℝ W = 1 ∧ ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ w ∈ W, T w = ε • w) ∨
      ∃ (e₁ e₂ : V) (θ : ℝ), 0 < θ ∧ θ < Real.pi ∧ ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧
        W = span ℝ {e₁, e₂} ∧
        T e₁ = Real.cos θ • e₁ + Real.sin θ • e₂ ∧ T e₂ = -Real.sin θ • e₁ + Real.cos θ • e₂)

variable [FiniteDimensional ℝ V]

private lemma symm_mem (T : V ≃ₗᵢ[ℝ] V) {U : Submodule ℝ V} (hU : ∀ x ∈ U, T x ∈ U) :
    ∀ x ∈ U, T.symm x ∈ U := by
  let f : U →ₗ[ℝ] U := (T.toLinearEquiv.toLinearMap).restrict hU
  have hinj : Function.Injective f := fun a b hab => by
    apply Subtype.ext
    have : T a = T b := congrArg Subtype.val hab
    exact T.injective this
  have hsurj := LinearMap.injective_iff_surjective.mp hinj
  intro x hx
  obtain ⟨y, hy⟩ := hsurj ⟨x, hx⟩
  have : T y = x := congrArg Subtype.val hy
  rw [← this, T.symm_apply_apply]
  exact y.2

private lemma exists_unit_eigen (T : V ≃ₗᵢ[ℝ] V) {U : Submodule ℝ V} (hU : ∀ x ∈ U, T x ∈ U)
    (hne : U ≠ ⊥) : ∃ v ∈ U, ‖v‖ = 1 ∧ ∃ μ : ℝ, T v + T.symm v = μ • v := by
  have hU' := symm_mem T hU
  let S : U →ₗ[ℝ] U :=
    { toFun := fun x => ⟨T x + T.symm x, U.add_mem (hU x x.2) (hU' x x.2)⟩
      map_add' := fun x y => by ext; simp only [Submodule.coe_add, map_add]; abel
      map_smul' := fun c x => by ext; simp [smul_add] }
  have hsym : S.IsSymmetric := by
    intro x y
    change ⟪T x + T.symm x, (y : V)⟫ = ⟪(x : V), T y + T.symm y⟫
    rw [inner_add_left, inner_add_right, inner_map_eq_flip T, inner_map_eq_flip T.symm,
      LinearIsometryEquiv.symm_symm]
    ring
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hne
  obtain ⟨w, hw⟩ := (hsym.hasEigenvalue_iSup_of_finiteDimensional).exists_hasEigenvector
  set μ := (⨆ x : {x : U // x ≠ 0}, RCLike.re ⟪S x, (x : U)⟫_ℝ / ‖(x : U)‖ ^ 2 : ℝ)
  have hw0 : (w : V) ≠ 0 := fun h => hw.2 (Subtype.ext h)
  have hSw : S w = μ • w := hw.apply_eq_smul
  refine ⟨‖(w : V)‖⁻¹ • (w : V), U.smul_mem _ w.2, ?_, μ, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
  · have h1 : T w + T.symm w = μ • (w : V) := congrArg Subtype.val hSw
    rw [map_smul, map_smul, ← smul_add, h1, smul_comm]

omit [FiniteDimensional ℝ V] in
private lemma block_of_eigen (T : V ≃ₗᵢ[ℝ] V) {v : V} (hv : ‖v‖ = 1) {μ : ℝ}
    (hμ : T v + T.symm v = μ • v) :
    ∃ W : Submodule ℝ V, v ∈ W ∧ W ≤ span ℝ {v, T v} ∧ T.IsRotationBlock W := by
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have hTv : ‖T v‖ = 1 := by rw [T.norm_map, hv]
  set c := ⟪T v, v⟫ with hc
  -- the eigenvalue is twice `⟪T v, v⟫`
  have hμc : μ = 2 * c := by
    have := congrArg (fun z => ⟪z, v⟫) hμ
    simp only [inner_add_left, real_inner_smul_left, hvv, mul_one] at this
    have h2 : ⟪T.symm v, v⟫ = c := by
      rw [inner_map_eq_flip T.symm, LinearIsometryEquiv.symm_symm, real_inner_comm]
    linarith
  -- applying `T` to the eigenvector equation
  have hTT : T (T v) = μ • T v - v := by
    have := congrArg T hμ
    rw [map_add, T.apply_symm_apply, map_smul] at this
    rw [← this]; abel
  set u := T v - c • v with hu
  by_cases hu0 : u = 0
  · -- `T v` is a multiple of `v`, necessarily `± v`
    have hTvc : T v = c • v := by rw [← sub_eq_zero]; exact hu0
    have hc1 : c = 1 ∨ c = -1 := by
      have := hTv
      rw [hTvc, norm_smul, hv, mul_one, Real.norm_eq_abs] at this
      rcases abs_eq (zero_le_one) |>.mp this with h | h
      · exact Or.inl h
      · exact Or.inr h
    refine ⟨span ℝ {v}, subset_span (Set.mem_singleton v),
      span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)), ?_, Or.inl ⟨?_, c, hc1, ?_⟩⟩
    · intro w hw
      obtain ⟨a, rfl⟩ := mem_span_singleton.mp hw
      rw [map_smul, hTvc, smul_smul]
      exact smul_mem _ _ (subset_span (Set.mem_singleton v))
    · exact finrank_span_singleton (norm_ne_zero_iff.mp (by rw [hv]; norm_num))
    · intro w hw
      obtain ⟨a, rfl⟩ := mem_span_singleton.mp hw
      rw [map_smul, hTvc, smul_comm]
  · -- `v` and the normalised component of `T v` orthogonal to `v`
    have huv : ⟪u, v⟫ = 0 := by
      rw [hu, inner_sub_left, real_inner_smul_left, hvv, ← hc]; ring
    have huu : ‖u‖ ^ 2 = 1 - c ^ 2 := by
      have h3 : ⟪v, T v⟫ = c := by rw [real_inner_comm]
      have : ⟪u, u⟫ = ⟪T v, T v⟫ - c ^ 2 := by
        simp only [hu, inner_sub_left, inner_sub_right, real_inner_smul_left,
          real_inner_smul_right, hvv, h3, ← hc]
        ring
      rw [← real_inner_self_eq_norm_sq, this, real_inner_self_eq_norm_sq, hTv]; ring
    set s := ‖u‖ with hs
    have hs0 : 0 < s := norm_pos_iff.mpr hu0
    set e₂ := s⁻¹ • u
    have he₂ : ‖e₂‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hs0.ne']
    have he12 : ⟪v, e₂⟫ = 0 := by
      rw [real_inner_smul_right, real_inner_comm, huv, mul_zero]
    have hcs : c ^ 2 + s ^ 2 = 1 := by rw [huu]; ring
    have hc_lt : c < 1 := by nlinarith
    have hc_gt : -1 < c := by nlinarith
    set θ := Real.arccos c
    have hcos : Real.cos θ = c := Real.cos_arccos hc_gt.le hc_lt.le
    have hsin : Real.sin θ = s := by
      rw [Real.sin_arccos, ← huu, Real.sqrt_sq (norm_nonneg _)]
    have hTe₁ : T v = Real.cos θ • v + Real.sin θ • e₂ := by
      rw [hcos, hsin, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul, hu]; abel
    have hTe₂ : T e₂ = -Real.sin θ • v + Real.cos θ • e₂ := by
      rw [hcos, hsin]
      change T (s⁻¹ • u) = -s • v + c • (s⁻¹ • u)
      rw [map_smul, hu, map_sub, map_smul, hTT, hμc]
      have hTv' : T v = c • v + u := by rw [hu]; abel
      rw [hTv']
      have hsne := hs0.ne'
      have key : s⁻¹ • ((2 * c) • (c • v + u) - v - c • (c • v + u)) =
          (s⁻¹ * (c ^ 2 - 1)) • v + (s⁻¹ * c) • u := by module
      rw [key, show c ^ 2 - 1 = -(s ^ 2) by linarith]
      have : s⁻¹ * -(s ^ 2) = -s := by field_simp
      rw [this, smul_smul, mul_comm c, add_sub_cancel_left]
    refine ⟨span ℝ {v, e₂}, subset_span (Set.mem_insert _ _), ?_, ?_, Or.inr
      ⟨v, e₂, θ, Real.arccos_pos.mpr hc_lt, Real.arccos_lt_pi.mpr hc_gt, hv, he₂, he12, rfl,
        hTe₁, hTe₂⟩⟩
    · apply span_le.mpr
      rintro x (rfl | rfl)
      · exact subset_span (Set.mem_insert _ _)
      · change s⁻¹ • u ∈ _
        apply smul_mem
        rw [hu]
        exact sub_mem (subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          (smul_mem _ _ (subset_span (Set.mem_insert _ _)))
    · intro w hw
      refine span_induction (p := fun w _ => T w ∈ span ℝ {v, e₂}) ?_ ?_ ?_ ?_ hw
      · rintro x (rfl | rfl)
        · rw [hTe₁]
          exact add_mem (smul_mem _ _ (subset_span (Set.mem_insert _ _)))
            (smul_mem _ _ (subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
        · rw [hTe₂]
          exact add_mem (smul_mem _ _ (subset_span (Set.mem_insert _ _)))
            (smul_mem _ _ (subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
      · simp
      · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
      · intro a x _ hx; rw [map_smul]; exact smul_mem _ _ hx

private lemma orthogonal_inf_invariant (T : V ≃ₗᵢ[ℝ] V) {U W : Submodule ℝ V}
    (hU : ∀ x ∈ U, T x ∈ U) (hW : ∀ x ∈ W, T x ∈ W) :
    ∀ x ∈ Wᗮ ⊓ U, T x ∈ Wᗮ ⊓ U := by
  have hW' := symm_mem T hW
  rintro x ⟨hxW, hxU⟩
  refine ⟨(mem_orthogonal _ _).mpr fun w hw => ?_, hU x hxU⟩
  rw [real_inner_comm, inner_map_eq_flip, real_inner_comm]
  exact (mem_orthogonal _ _).mp hxW _ (hW' w hw)

private lemma decompose_invariant (T : V ≃ₗᵢ[ℝ] V) :
    ∀ (n : ℕ) (U : Submodule ℝ V), finrank ℝ U = n → (∀ x ∈ U, T x ∈ U) →
      ∃ (k : ℕ) (W : Fin k → Submodule ℝ V), (∀ i j, i ≠ j → W i ⟂ W j) ∧
        (⨆ i, W i) = U ∧ ∀ i, T.IsRotationBlock (W i) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U hUn hU
  by_cases hbot : U = ⊥
  · exact ⟨0, Fin.elim0, fun i => i.elim0, by rw [hbot]; exact iSup_of_empty _,
      fun i => i.elim0⟩
  obtain ⟨v, hvU, hv, μ, hμ⟩ := exists_unit_eigen T hU hbot
  obtain ⟨W₀, hvW, hWspan, hblock⟩ := block_of_eigen T hv hμ
  have hWU : W₀ ≤ U := hWspan.trans (span_le.mpr (by
    rintro x (rfl | rfl)
    · exact hvU
    · exact hU v hvU))
  have hW0 : W₀ ≠ ⊥ := fun h => by
    rw [h, mem_bot] at hvW
    rw [hvW, norm_zero] at hv
    exact zero_ne_one hv
  have hrank := finrank_add_inf_finrank_orthogonal hWU
  have hpos : 0 < finrank ℝ W₀ :=
    Nat.pos_of_ne_zero fun h => hW0 (Submodule.finrank_eq_zero.mp h)
  obtain ⟨k, W', hW'orth, hW'sup, hW'block⟩ := ih (finrank ℝ ↥(W₀ᗮ ⊓ U)) (by omega) (W₀ᗮ ⊓ U) rfl
    (orthogonal_inf_invariant T hU fun x hx ↦ hblock.1 hx)
  refine ⟨k + 1, Fin.cons W₀ W', ?_, ?_, ?_⟩
  · intro i j hij
    have hW'le : ∀ j, W' j ≤ W₀ᗮ := fun j =>
      (le_iSup W' j).trans (hW'sup.le.trans inf_le_left)
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j =>
        simp only [Fin.cons_zero, Fin.cons_succ]
        exact (Submodule.isOrtho_orthogonal_right W₀).mono_right (hW'le j)
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero, Fin.cons_succ]
        exact ((Submodule.isOrtho_orthogonal_right W₀).mono_right (hW'le i)).symm
      | succ j =>
        simp only [Fin.cons_succ]
        exact hW'orth i j (fun h => hij (by rw [h]))
  · have hsup : (⨆ i, (Fin.cons W₀ W' : Fin (k + 1) → Submodule ℝ V) i) = W₀ ⊔ ⨆ j, W' j := by
      apply le_antisymm
      · refine iSup_le fun i => ?_
        induction i using Fin.cases with
        | zero => exact le_sup_left
        | succ j => exact (le_iSup W' j).trans le_sup_right
      · refine sup_le ?_ (iSup_le fun j => ?_)
        · exact le_iSup_of_le 0 le_rfl
        · exact le_iSup_of_le j.succ le_rfl
    rw [hsup, hW'sup]
    exact sup_orthogonal_inf_of_hasOrthogonalProjection hWU
  · intro i
    induction i using Fin.cases with
    | zero => exact hblock
    | succ i => exact hW'block i

/-- **Normal form of an orthogonal transformation, on an invariant subspace.** Let `T` be a linear
isometry of a finite-dimensional real inner product space and `U` a subspace with
`Set.MapsTo T U U`. Then there are finitely many subspaces `W i`, pairwise orthogonal, with
`⨆ i, W i = U`, each a rotation block of `T`. -/
theorem exists_isRotationBlock_of_mapsTo (T : V ≃ₗᵢ[ℝ] V) {U : Submodule ℝ V}
    (hU : Set.MapsTo T U U) :
    ∃ (k : ℕ) (W : Fin k → Submodule ℝ V), (∀ i j, i ≠ j → W i ⟂ W j) ∧
      (⨆ i, W i) = U ∧ ∀ i, T.IsRotationBlock (W i) :=
  decompose_invariant T _ U rfl fun _ hx ↦ hU hx

/-- **Normal form of an orthogonal transformation.** Let `T` be a linear isometry of a
finite-dimensional real inner product space `V`. Then there are finitely many subspaces `W i`,
pairwise orthogonal, with `⨆ i, W i = ⊤`, each a rotation block of `T`: either a line on which
`T w = ε • w` with `ε = ± 1`, or the span of orthonormal `e₁`, `e₂` with
`T e₁ = cos θ • e₁ + sin θ • e₂` and `T e₂ = -sin θ • e₁ + cos θ • e₂` for some `0 < θ < π`. -/
theorem exists_isRotationBlock (T : V ≃ₗᵢ[ℝ] V) :
    ∃ (k : ℕ) (W : Fin k → Submodule ℝ V), (∀ i j, i ≠ j → W i ⟂ W j) ∧
      (⨆ i, W i) = ⊤ ∧ ∀ i, T.IsRotationBlock (W i) :=
  T.exists_isRotationBlock_of_mapsTo fun _ _ ↦ mem_top

end LinearIsometryEquiv
