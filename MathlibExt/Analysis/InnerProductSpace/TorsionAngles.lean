/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.OrthogonalNormalForm
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Torsion angles and conjugacy of orthogonal transformations

Let `T` be a linear isometry of a finite-dimensional real inner product space `V`. By
`LinearIsometryEquiv.exists_isRotationBlock`, `V` is an orthogonal sum of rotation blocks of `T`:
lines on which `T = ± 1` and planes on which `T` rotates by an angle in `(0, π)`. We attach to
each block an angle in `[0, π]`: `0` on a line where `T = 1`, `π` on a line where `T = -1`, and the
rotation angle on a plane. The *torsion angles* of `T` form the multiset of the block angles of
such a decomposition.

For `θ ∈ [0, π]`, the number of blocks of angle `θ` is determined by `T`: times the dimension of
a block of angle `θ` (`1` if `θ ∈ {0, π}`, `2` otherwise), it is the dimension of the kernel of
`T ^ 2 - 2 cos θ • T + 1`. (Outside `[0, π]` there are no blocks of angle `θ`, but this kernel
need not vanish: for the identity of `ℝ` and `θ = 2π` it is all of `ℝ`.) Hence the torsion angles
do not depend on the decomposition, they are invariant under conjugation by linear isometries, and
two linear isometries with the same torsion angles are conjugate: matching the blocks of equal
angles gives orthonormal bases in which both maps have the same matrix. Since a rotation block of
`T` is a rotation block of `T⁻¹` with the same angle, `T` is conjugate to `T⁻¹`.

## Main definitions

* `LinearIsometryEquiv.rotationBlockAngle T W`: the angle of a rotation block `W` of `T`.
* `LinearIsometryEquiv.IsRotationBlockDecomposition T W`: `W : Fin k → Submodule ℝ V` is a
  decomposition of `V` into pairwise orthogonal rotation blocks of `T`, and
  `LinearIsometryEquiv.blockAngles T W` is the multiset of their angles.
* `LinearIsometryEquiv.torsionAngles T`: the torsion angles of `T`.

## Main results

* `LinearIsometryEquiv.IsRotationBlockDecomposition.blockAngles_eq_torsionAngles`: every
  decomposition into rotation blocks has the torsion angles as its multiset of angles.
* `LinearIsometryEquiv.count_torsionAngles_mul`: the multiplicity of `θ` in terms of
  `ker (T ^ 2 - 2 cos θ • T + 1)`.
* `LinearIsometryEquiv.torsionAngles_eq_iff_exists_conj`, `torsionAngles_eq_iff_isConj`: two
  linear isometries of `V` have the same torsion angles if and only if they are conjugate by a
  linear isometry.
* `LinearIsometryEquiv.torsionAngles_symm`, `LinearIsometryEquiv.exists_conj_symm`,
  `LinearIsometryEquiv.isConj_inv`: `T` and `T⁻¹` have the same torsion angles, so they are
  conjugate.

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, Graduate Texts in Mathematics 149,
  Springer, §5.4 and §8.2.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

public section

noncomputable section

namespace LinearIsometryEquiv

open Module Submodule
open scoped InnerProductSpace RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private lemma mapsTo_symm (T : V ≃ₗᵢ[ℝ] V) {U : Submodule ℝ V} (hU : Set.MapsTo T U U) :
    Set.MapsTo T.symm U U := by
  let f : U →ₗ[ℝ] U := (T.toLinearEquiv.toLinearMap).restrict fun x hx ↦ hU hx
  have hinj : Function.Injective f := fun a b hab ↦
    Subtype.ext (T.injective (congrArg Subtype.val hab))
  intro x hx
  obtain ⟨y, hy⟩ := (LinearMap.injective_iff_surjective.mp hinj) ⟨x, hx⟩
  have : T y = x := congrArg Subtype.val hy
  rw [← this, T.symm_apply_apply]
  exact y.2

/-! ### Angles of rotation blocks -/

private def blockDim (θ : ℝ) : ℕ := if θ = 0 ∨ θ = Real.pi then 1 else 2

private def blockRotEntry (θ : ℝ) {n : ℕ} (a c : Fin n) : ℝ :=
  if (a : ℕ) = c then Real.cos θ
  else if (a : ℕ) = 0 ∧ (c : ℕ) = 1 then Real.sin θ
  else if (a : ℕ) = 1 ∧ (c : ℕ) = 0 then -Real.sin θ else 0

private def BlockSpec (T : V ≃ₗᵢ[ℝ] V) (W : Submodule ℝ V) (θ : ℝ) : Prop :=
  θ ∈ Set.Icc 0 Real.pi ∧ finrank ℝ W = blockDim θ ∧ Set.MapsTo T W W ∧
    (∀ w ∈ W, T (T w) = (2 * Real.cos θ) • T w - w) ∧
    (∀ w ∈ W, ⟪T w, w⟫ = Real.cos θ * ‖w‖ ^ 2) ∧
    ∃ b : OrthonormalBasis (Fin (finrank ℝ W)) ℝ W,
      ∀ a c, ⟪T (b a : V), (b c : V)⟫ = blockRotEntry θ a c

private lemma blockDim_pos (θ : ℝ) : 0 < blockDim θ := by
  unfold blockDim; split_ifs <;> norm_num

omit [FiniteDimensional ℝ V] in
private theorem blockSpec_unique {T : V ≃ₗᵢ[ℝ] V} {W : Submodule ℝ V} {θ θ' : ℝ}
    (h : BlockSpec T W θ) (h' : BlockSpec T W θ') : θ = θ' := by
  obtain ⟨hθ, hdim, -, -, hc, b, -⟩ := h
  obtain ⟨hθ', -, -, -, hc', -⟩ := h'
  have hpos : 0 < finrank ℝ W := by rw [hdim]; exact blockDim_pos θ
  set u : V := (b ⟨0, hpos⟩ : V)
  have hu : ‖u‖ = 1 := by
    change ‖(b ⟨0, hpos⟩ : V)‖ = 1
    exact (b.orthonormal.1 ⟨0, hpos⟩ :)
  have h1 := hc u (b ⟨0, hpos⟩).2
  have h2 := hc' u (b ⟨0, hpos⟩).2
  rw [hu, one_pow, mul_one] at h1 h2
  exact Real.injOn_cos hθ hθ' (h1.symm.trans h2)

private lemma exists_basis_of_orthonormal {W : Submodule ℝ V} {n : ℕ} (hn : finrank ℝ W = n)
    (v : Fin n → V) (hv : ∀ a, v a ∈ W) (hon : Orthonormal ℝ v) :
    ∃ b : OrthonormalBasis (Fin (finrank ℝ W)) ℝ W, ∀ a, (b a : V) = v (finCongr hn a) := by
  let v' : Fin (finrank ℝ W) → W := fun a => ⟨v (finCongr hn a), hv _⟩
  have hon' : Orthonormal ℝ v' := by
    rw [orthonormal_iff_ite] at hon ⊢
    intro a c
    have := hon (finCongr hn a) (finCongr hn c)
    simp only [Submodule.coe_inner, v'] at this ⊢
    rw [this]
    simp
  have hspan : Submodule.span ℝ (Set.range v') = ⊤ := by
    by_cases h0 : finrank ℝ W = 0
    · have : Subsingleton W := Module.finrank_zero_iff.mp h0
      exact Subsingleton.elim _ _
    · have : Nonempty (Fin (finrank ℝ W)) := ⟨⟨0, Nat.pos_of_ne_zero h0⟩⟩
      exact hon'.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)
  exact ⟨OrthonormalBasis.mk hon' hspan.ge, fun a => by simp [v']⟩

private theorem exists_blockSpec {T : V ≃ₗᵢ[ℝ] V} {W : Submodule ℝ V} (h : T.IsRotationBlock W) :
    ∃ θ, BlockSpec T W θ := by
  obtain ⟨hinv, ⟨hdim, ε, hε, hTε⟩ | ⟨e₁, e₂, θ, hθ0, hθπ, h1, h2, h12, hW, hT1, hT2⟩⟩ := h
  · -- a line with `T = ε`
    set φ : ℝ := if ε = 1 then 0 else Real.pi with hφ
    have hm1 : (-1 : ℝ) ≠ 1 := by norm_num
    have hcos : Real.cos φ = ε := by
      rcases hε with rfl | rfl
      · simp [hφ]
      · simp [hφ, hm1]
    have hdimφ : blockDim φ = 1 := by
      unfold blockDim; rw [ite_eq_left_iff.mpr]; intro hno; exfalso; apply hno
      rcases hε with rfl | rfl
      · left; simp [hφ]
      · right; simp [hφ, hm1]
    have hεsq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    obtain ⟨w₀, hw₀, hw₀ne⟩ : ∃ w ∈ W, w ≠ 0 := by
      by_contra hno
      push Not at hno
      have : W = ⊥ := (Submodule.eq_bot_iff W).mpr hno
      rw [this, finrank_bot] at hdim
      exact zero_ne_one hdim
    set u : V := ‖w₀‖⁻¹ • w₀
    have huW : u ∈ W := W.smul_mem _ hw₀
    have hu : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀ne)]
    obtain ⟨b, hb⟩ := exists_basis_of_orthonormal hdim (fun _ => u) (fun _ => huW) (by
      have : Subsingleton (Fin 1) := inferInstance
      rw [orthonormal_iff_ite]
      intro a c
      rw [Subsingleton.elim a c, ite_eq_left rfl, real_inner_self_eq_norm_sq, hu, one_pow])
    refine ⟨φ, ⟨?_, ?_, hinv, fun w hw => ?_, fun w hw => ?_, b, fun a c => ?_⟩⟩
    · rcases hε with rfl | rfl
      · simp [hφ, Real.pi_pos.le]
      · have : ¬ (-1 : ℝ) = 1 := by norm_num
        simp [hφ, this, Real.pi_pos.le]
    · rw [hdim, hdimφ]
    · have e1 := hTε w hw
      have e2 := hTε (T w) (hinv hw)
      rw [e2, e1, hcos, smul_smul, smul_smul, show 2 * ε * ε = 2 * (ε * ε) by ring, hεsq]
      module
    · rw [hTε w hw, real_inner_smul_left, hcos, real_inner_self_eq_norm_sq]
    · have : Subsingleton (Fin (finrank ℝ W)) := by rw [hdim]; infer_instance
      rw [hb, hb, Subsingleton.elim a c]
      have hrot : blockRotEntry φ c c = Real.cos φ := by simp [blockRotEntry]
      rw [hrot, hTε u huW, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, hcos]
      ring
  · -- a plane with the rotation matrix `B(θ)`
    have he₁ : e₁ ∈ W := by rw [hW]; exact Submodule.subset_span (by simp)
    have he₂ : e₂ ∈ W := by rw [hW]; exact Submodule.subset_span (by simp)
    have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact h12
    have hon : Orthonormal ℝ ![e₁, e₂] := by
      rw [orthonormal_iff_ite]
      intro a c
      fin_cases a <;> fin_cases c <;> simp [h1, h2, h12, h21]
    have hdimW : finrank ℝ W = 2 := by
      have hrange : Set.range ![e₁, e₂] = {e₁, e₂} := by
        ext x; simp [eq_comm, or_comm]
      rw [hW, ← hrange, finrank_span_eq_card hon.linearIndependent]
      simp
    have hdimθ : blockDim θ = 2 := by
      unfold blockDim; rw [ite_eq_right_iff.mpr]; intro h; exfalso
      rcases h with h | h
      · exact hθ0.ne' h
      · exact hθπ.ne h
    have hmem : ∀ w ∈ W, ∃ x y : ℝ, x • e₁ + y • e₂ = w := fun w hw => by
      rw [hW] at hw; exact Submodule.mem_span_pair.mp hw
    obtain ⟨b, hb⟩ := exists_basis_of_orthonormal hdimW ![e₁, e₂]
      (fun a => by fin_cases a <;> simp [he₁, he₂]) hon
    have hsc := Real.sin_sq_add_cos_sq θ
    refine ⟨θ, ⟨⟨hθ0.le, hθπ.le⟩, by rw [hdimW, hdimθ], hinv, fun w hw => ?_, fun w hw => ?_, b,
      fun a c => ?_⟩⟩
    · obtain ⟨x, y, rfl⟩ := hmem w hw
      simp only [map_add, map_smul, hT1, hT2]
      linear_combination (norm := module) hsc • (-(x • e₁ + y • e₂))
    · obtain ⟨x, y, rfl⟩ := hmem w hw
      simp only [map_add, map_smul, hT1, hT2]
      have hee1 : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h1, one_pow]
      have hee2 : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h2, one_pow]
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hee1, hee2, h12, h21]
      ring
    · have key : ∀ a' c' : Fin 2, ⟪T (![e₁, e₂] a'), ![e₁, e₂] c'⟫ = blockRotEntry θ a' c' := by
        intro a' c'
        fin_cases a' <;> fin_cases c' <;>
          simp [blockRotEntry, hT1, hT2, inner_add_left, real_inner_smul_left, h1, h2, h12, h21]
      rw [hb, hb]
      exact key _ _

/-- The angle of a rotation block `W` of `T`: the unique `θ ∈ [0, π]` with `cos θ = ⟪T u, u⟫` for
every unit vector `u ∈ W` (`cos_rotationBlockAngle`). It is `0` or `π` on a line and the rotation
angle on a plane. Its value is unspecified if `W` is not a rotation block. -/
def rotationBlockAngle (T : V ≃ₗᵢ[ℝ] V) (W : Submodule ℝ V) : ℝ :=
  Classical.epsilon (BlockSpec T W)

private theorem blockAngle_spec {T : V ≃ₗᵢ[ℝ] V} {W : Submodule ℝ V} (h : T.IsRotationBlock W) :
    BlockSpec T W (rotationBlockAngle T W) := by
  exact Classical.epsilon_spec (exists_blockSpec h)

omit [FiniteDimensional ℝ V] in
private theorem blockAngle_eq_of_spec {T : V ≃ₗᵢ[ℝ] V} {W : Submodule ℝ V} {θ : ℝ}
    (h : BlockSpec T W θ) : rotationBlockAngle T W = θ := by
  exact blockSpec_unique (Classical.epsilon_spec ⟨θ, h⟩) h

/-- For a unit vector `u` of a rotation block `W` of `T`,
`cos (T.rotationBlockAngle W) = ⟪T u, u⟫`. -/
theorem cos_rotationBlockAngle {T : V ≃ₗᵢ[ℝ] V} {W : Submodule ℝ V}
    (h : T.IsRotationBlock W) {u : V}
    (hu : u ∈ W) (hu1 : ‖u‖ = 1) : Real.cos (rotationBlockAngle T W) = ⟪T u, u⟫ := by
  rw [(blockAngle_spec h).2.2.2.2.1 u hu, hu1, one_pow, mul_one]

private theorem blockAngle_literal {T : V ≃ₗᵢ[ℝ] V} {W : Submodule ℝ V} (h : T.IsRotationBlock W) :
    ((∀ w ∈ W, T w = w) → rotationBlockAngle T W = 0) ∧ ((∀ w ∈ W, T w = -w) → W ≠ ⊥ →
      rotationBlockAngle T W = Real.pi) ∧
      ∀ (e₁ e₂ : V) (θ : ℝ), 0 < θ → θ < Real.pi → e₁ ∈ W → ‖e₁‖ = 1 → ⟪e₁, e₂⟫ = 0 →
        T e₁ = Real.cos θ • e₁ + Real.sin θ • e₂ → rotationBlockAngle T W = θ := by
  have hspec := blockAngle_spec h
  have hpos : 0 < finrank ℝ W := by rw [hspec.2.1]; exact blockDim_pos _
  obtain ⟨w₀, hw₀, hw₀ne⟩ : ∃ w ∈ W, w ≠ 0 := by
    by_contra hno
    push Not at hno
    have : W = ⊥ := (Submodule.eq_bot_iff W).mpr hno
    rw [this, finrank_bot] at hpos
    exact lt_irrefl 0 hpos
  set u : V := ‖w₀‖⁻¹ • w₀
  have huW : u ∈ W := W.smul_mem _ hw₀
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀ne)]
  have hθI := hspec.1
  refine ⟨fun h1 => ?_, fun h1 _ => ?_, fun e₁ e₂ θ h0 hπ he₁ he₁1 h12 hT => ?_⟩
  · have hc := cos_rotationBlockAngle h huW hu
    rw [h1 u huW, real_inner_self_eq_norm_sq, hu, one_pow] at hc
    exact Real.injOn_cos hθI ⟨le_rfl, Real.pi_pos.le⟩ (hc.trans Real.cos_zero.symm)
  · have hc := cos_rotationBlockAngle h huW hu
    rw [h1 u huW, inner_neg_left, real_inner_self_eq_norm_sq, hu, one_pow] at hc
    exact Real.injOn_cos hθI ⟨Real.pi_pos.le, le_rfl⟩ (hc.trans Real.cos_pi.symm)
  · have hc := cos_rotationBlockAngle h he₁ he₁1
    rw [hT, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he₁1, real_inner_comm, h12] at hc
    simp only [one_pow, mul_one, mul_zero, add_zero] at hc
    exact Real.injOn_cos hθI ⟨h0.le, hπ.le⟩ hc

/-- The angle of a rotation block lies in `[0, π]`. -/
theorem rotationBlockAngle_mem_Icc {T : V ≃ₗᵢ[ℝ] V} {W : Submodule ℝ V} (h : T.IsRotationBlock W) :
    T.rotationBlockAngle W ∈ Set.Icc 0 Real.pi :=
  (blockAngle_spec h).1

/-- A rotation block on which `T` is the identity has angle `0`. -/
theorem rotationBlockAngle_eq_zero {T : V ≃ₗᵢ[ℝ] V} {W : Submodule ℝ V} (h : T.IsRotationBlock W)
    (hW : ∀ w ∈ W, T w = w) : T.rotationBlockAngle W = 0 :=
  (blockAngle_literal h).1 hW

/-- A rotation block on which `T = -1` has angle `π`. -/
theorem rotationBlockAngle_eq_pi {T : V ≃ₗᵢ[ℝ] V} {W : Submodule ℝ V} (h : T.IsRotationBlock W)
    (hW : ∀ w ∈ W, T w = -w) : T.rotationBlockAngle W = Real.pi := by
  refine (blockAngle_literal h).2.1 hW fun hbot ↦ ?_
  have hdim := (blockAngle_spec h).2.1
  rw [hbot, finrank_bot] at hdim
  exact (blockDim_pos _).ne hdim

/-- If a rotation block `W` of `T` contains a unit vector `e₁` with
`T e₁ = cos θ • e₁ + sin θ • e₂` for some `e₂ ⊥ e₁` and `0 < θ < π`, then its angle is `θ`. -/
theorem rotationBlockAngle_eq_of_apply_eq {T : V ≃ₗᵢ[ℝ] V} {W : Submodule ℝ V}
    (h : T.IsRotationBlock W) {e₁ e₂ : V} {θ : ℝ} (hθ : 0 < θ) (hθπ : θ < Real.pi) (he₁ : e₁ ∈ W)
    (h1 : ‖e₁‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0) (hT : T e₁ = Real.cos θ • e₁ + Real.sin θ • e₂) :
    T.rotationBlockAngle W = θ :=
  (blockAngle_literal h).2.2 e₁ e₂ θ hθ hθπ he₁ h1 h12 hT

/-! ### Decompositions into rotation blocks and torsion angles -/

/-- `W : Fin k → Submodule ℝ V` decomposes `V` into rotation blocks of `T`: the `W i` are pairwise
orthogonal, their supremum is `⊤`, and each is a rotation block of `T`. -/
def IsRotationBlockDecomposition (T : V ≃ₗᵢ[ℝ] V) {k : ℕ} (W : Fin k → Submodule ℝ V) : Prop :=
  (∀ i j, i ≠ j → W i ⟂ W j) ∧ (⨆ i, W i) = ⊤ ∧ ∀ i, T.IsRotationBlock (W i)

/-- The multiset of the angles `T.rotationBlockAngle (W i)` of a family of subspaces. -/
def blockAngles (T : V ≃ₗᵢ[ℝ] V) {k : ℕ} (W : Fin k → Submodule ℝ V) : Multiset ℝ :=
  (Finset.univ : Finset (Fin k)).val.map fun i => rotationBlockAngle T (W i)

omit [FiniteDimensional ℝ V] in
theorem isRotationBlockDecomposition_iff {T : V ≃ₗᵢ[ℝ] V} {k : ℕ} {W : Fin k → Submodule ℝ V} :
    T.IsRotationBlockDecomposition W ↔
      (∀ i j, i ≠ j → W i ⟂ W j) ∧ (⨆ i, W i) = ⊤ ∧ ∀ i, T.IsRotationBlock (W i) := by
  rw [IsRotationBlockDecomposition]

omit [FiniteDimensional ℝ V] in
theorem IsRotationBlockDecomposition.isOrtho {T : V ≃ₗᵢ[ℝ] V} {k : ℕ} {W : Fin k → Submodule ℝ V}
    (h : T.IsRotationBlockDecomposition W) {i j : Fin k} (hij : i ≠ j) : W i ⟂ W j :=
  h.1 i j hij

omit [FiniteDimensional ℝ V] in
theorem IsRotationBlockDecomposition.iSup_eq_top {T : V ≃ₗᵢ[ℝ] V} {k : ℕ}
    {W : Fin k → Submodule ℝ V} (h : T.IsRotationBlockDecomposition W) : (⨆ i, W i) = ⊤ :=
  h.2.1

omit [FiniteDimensional ℝ V] in
theorem IsRotationBlockDecomposition.isRotationBlock {T : V ≃ₗᵢ[ℝ] V} {k : ℕ}
    {W : Fin k → Submodule ℝ V} (h : T.IsRotationBlockDecomposition W) (i : Fin k) :
    T.IsRotationBlock (W i) :=
  h.2.2 i

omit [FiniteDimensional ℝ V] in
theorem blockAngles_eq_map {T : V ≃ₗᵢ[ℝ] V} {k : ℕ} (W : Fin k → Submodule ℝ V) :
    blockAngles T W =
      (Finset.univ : Finset (Fin k)).val.map fun i ↦ T.rotationBlockAngle (W i) := by
  rw [blockAngles]

omit [FiniteDimensional ℝ V] in
theorem mem_blockAngles {T : V ≃ₗᵢ[ℝ] V} {k : ℕ} {W : Fin k → Submodule ℝ V} {θ : ℝ} :
    θ ∈ blockAngles T W ↔ ∃ i, T.rotationBlockAngle (W i) = θ := by
  simp [blockAngles]

private def pOp (T : V ≃ₗᵢ[ℝ] V) (θ : ℝ) : V →ₗ[ℝ] V :=
  T.toLinearMap ∘ₗ T.toLinearMap - (2 * Real.cos θ) • T.toLinearMap + LinearMap.id

omit [FiniteDimensional ℝ V] in
private lemma pOp_apply (T : V ≃ₗᵢ[ℝ] V) (θ : ℝ) (v : V) :
    pOp T θ v = T (T v) - (2 * Real.cos θ) • T v + v := rfl

section NormalForm

variable {T : V ≃ₗᵢ[ℝ] V} {k : ℕ} {W : Fin k → Submodule ℝ V}

omit [FiniteDimensional ℝ V] in
private lemma IsRotationBlockDecomposition.orthogonalFamily (h : IsRotationBlockDecomposition T W) :
    OrthogonalFamily ℝ (fun i => W i) (fun i => (W i).subtypeₗᵢ) :=
  orthogonalFamily_iff_pairwise.mpr fun i j hij => h.1 i j hij

private lemma IsRotationBlockDecomposition.isInternal
    (h : IsRotationBlockDecomposition T W) : DirectSum.IsInternal W :=
  (h.orthogonalFamily.isInternal_iff).mpr (by rw [h.2.1, Submodule.top_orthogonal_eq_bot])

private def IsRotationBlockDecomposition.blockBasis (h : IsRotationBlockDecomposition T W)
    (i : Fin k) :
    OrthonormalBasis (Fin (finrank ℝ (W i))) ℝ (W i) :=
  (blockAngle_spec (h.2.2 i)).2.2.2.2.2.choose

private lemma IsRotationBlockDecomposition.blockBasis_gram (h : IsRotationBlockDecomposition T W)
    (i : Fin k) (a c) :
    ⟪T (h.blockBasis i a : V), (h.blockBasis i c : V)⟫ =
      blockRotEntry (rotationBlockAngle T (W i)) a c :=
  (blockAngle_spec (h.2.2 i)).2.2.2.2.2.choose_spec a c

private def IsRotationBlockDecomposition.collectedBasis (h : IsRotationBlockDecomposition T W) :
    OrthonormalBasis (Σ i : Fin k, Fin (finrank ℝ (W i))) ℝ V :=
  h.isInternal.collectedOrthonormalBasis h.orthogonalFamily h.blockBasis

private lemma IsRotationBlockDecomposition.collectedBasis_apply
    (h : IsRotationBlockDecomposition T W)
    (p : Σ i : Fin k, Fin (finrank ℝ (W i))) :
    h.collectedBasis p = (h.blockBasis p.1 p.2 : V) := by
  simp [IsRotationBlockDecomposition.collectedBasis, DirectSum.IsInternal.collectedOrthonormalBasis]

private lemma IsRotationBlockDecomposition.collectedBasis_mem (h : IsRotationBlockDecomposition T W)
    (p : Σ i : Fin k, Fin (finrank ℝ (W i))) :
    h.collectedBasis p ∈ W p.1 := by
  rw [h.collectedBasis_apply]; exact (h.blockBasis p.1 p.2).2

private lemma IsRotationBlockDecomposition.inner_ker
    (h : IsRotationBlockDecomposition T W) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi)
    (i : Fin k) (hi : rotationBlockAngle T (W i) ≠ θ) {u : V} (hu : u ∈ W i) {v : V}
    (hv : pOp T θ v = 0) : ⟪u, v⟫ = 0 := by
  have hspec := blockAngle_spec (h.2.2 i)
  set φ := rotationBlockAngle T (W i)
  have hcos : Real.cos φ ≠ Real.cos θ := fun e => hi (Real.injOn_cos hspec.1 hθ e)
  have hsymm : T.symm u ∈ W i := mapsTo_symm T hspec.2.2.1 hu
  have hrel : T u + T.symm u = (2 * Real.cos φ) • u := by
    have := hspec.2.2.2.1 (T.symm u) hsymm
    rw [LinearIsometryEquiv.apply_symm_apply] at this
    rw [this]; abel
  have hv' : T (T v) - (2 * Real.cos θ) • T v + v = 0 := hv
  have h1 : ⟪T u, T (T v)⟫ = ⟪u, T v⟫ := T.inner_map_map u (T v)
  have h2 : ⟪T u, T v⟫ = ⟪u, v⟫ := T.inner_map_map u v
  have h3 : ⟪u, T v⟫ = ⟪T.symm u, v⟫ := by
    rw [← T.inner_map_map (T.symm u) v, LinearIsometryEquiv.apply_symm_apply]
  have key : ⟪T u, T (T v) - (2 * Real.cos θ) • T v + v⟫ = 0 := by rw [hv', inner_zero_right]
  rw [inner_add_right, inner_sub_right, real_inner_smul_right, h1, h2, h3] at key
  have hsum : ⟪T u + T.symm u, v⟫ = (2 * Real.cos φ) * ⟪u, v⟫ := by
    rw [hrel, real_inner_smul_left]
  rw [inner_add_left] at hsum
  have : (2 * Real.cos φ - 2 * Real.cos θ) * ⟪u, v⟫ = 0 := by linarith
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd (by linarith : Real.cos φ = Real.cos θ) hcos
  · exact h0

private theorem IsRotationBlockDecomposition.ker_pOp
    (h : IsRotationBlockDecomposition T W) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) :
    LinearMap.ker (pOp T θ) = Submodule.span ℝ (Set.range fun q :
      {p : Σ i : Fin k, Fin (finrank ℝ (W i)) // rotationBlockAngle T (W p.1) = θ} =>
        h.collectedBasis q.1) := by
  apply le_antisymm
  · intro v hv
    rw [LinearMap.mem_ker] at hv
    rw [← h.collectedBasis.sum_repr' v]
    have hsplit : ∑ p, ⟪h.collectedBasis p, v⟫ • h.collectedBasis p =
        ∑ p ∈ Finset.univ.filter (fun p : Σ i : Fin k, Fin (finrank ℝ (W i)) =>
          rotationBlockAngle T (W p.1) = θ), ⟪h.collectedBasis p, v⟫ • h.collectedBasis p := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs with hp
      · rfl
      · rw [h.inner_ker hθ p.1 hp (h.collectedBasis_mem p) hv, zero_smul]
    rw [hsplit]
    refine Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨⟨p, hp⟩, rfl⟩
    have hspec := blockAngle_spec (h.2.2 p.1)
    rw [SetLike.mem_coe, LinearMap.mem_ker, pOp_apply, hspec.2.2.2.1 _ (h.collectedBasis_mem p), hp]
    abel

private theorem IsRotationBlockDecomposition.finrank_ker
    (h : IsRotationBlockDecomposition T W) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) :
    finrank ℝ (LinearMap.ker (pOp T θ)) = Multiset.count θ (blockAngles T W) * blockDim θ := by
  classical
  have hli : LinearIndependent ℝ (fun q : {p : Σ i : Fin k, Fin (finrank ℝ (W i)) //
      rotationBlockAngle T (W p.1) = θ} => h.collectedBasis q.1) :=
    h.collectedBasis.orthonormal.linearIndependent.comp _ Subtype.val_injective
  rw [h.ker_pOp hθ, finrank_span_eq_card hli, Fintype.card_subtype]
  have hfilter : (Finset.univ.filter fun p : Σ i : Fin k, Fin (finrank ℝ (W i)) =>
      rotationBlockAngle T (W p.1) = θ) =
          (Finset.univ.filter fun i : Fin k => rotationBlockAngle T (W i) = θ).sigma
        fun _ => Finset.univ := by
    ext p; simp
  rw [hfilter, Finset.card_sigma]
  have hdim : ∀ i ∈ Finset.univ.filter (fun i : Fin k => rotationBlockAngle T (W i) = θ),
      (Finset.univ : Finset (Fin (finrank ℝ (W i)))).card = blockDim θ := by
    intro i hi
    rw [Finset.card_univ, Fintype.card_fin, (blockAngle_spec (h.2.2 i)).2.1,
      (Finset.mem_filter.mp hi).2]
  rw [Finset.sum_congr rfl hdim, Finset.sum_const, smul_eq_mul, blockAngles, Multiset.count_map]
  congr 1
  rw [← Finset.filter_val, Finset.card_val]
  congr 1
  ext i; simp [eq_comm]

private lemma IsRotationBlockDecomposition.angles_mem
    (h : IsRotationBlockDecomposition T W) {θ : ℝ} (hθ : θ ∈ blockAngles T W) :
    θ ∈ Set.Icc 0 Real.pi := by
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hθ
  exact (blockAngle_spec (h.2.2 i)).1

end NormalForm

private theorem angles_eq_of_finrank {T S : V ≃ₗᵢ[ℝ] V} {k l : ℕ} {W : Fin k → Submodule ℝ V}
    {W' : Fin l → Submodule ℝ V} (hW : IsRotationBlockDecomposition T W)
    (hW' : IsRotationBlockDecomposition S W')
    (hdim : ∀ θ ∈ Set.Icc 0 Real.pi,
      finrank ℝ (LinearMap.ker (pOp T θ)) = finrank ℝ (LinearMap.ker (pOp S θ))) :
    blockAngles T W = blockAngles S W' := by
  classical
  ext θ
  by_cases hθ : θ ∈ Set.Icc 0 Real.pi
  · have := hdim θ hθ
    rw [hW.finrank_ker hθ, hW'.finrank_ker hθ] at this
    exact Nat.eq_of_mul_eq_mul_right (blockDim_pos θ) this
  · rw [Multiset.count_eq_zero.mpr fun hm => hθ (hW.angles_mem hm),
      Multiset.count_eq_zero.mpr fun hm => hθ (hW'.angles_mem hm)]

private theorem angles_eq_of_normalForm {T : V ≃ₗᵢ[ℝ] V} {k l : ℕ} {W : Fin k → Submodule ℝ V}
    {W' : Fin l → Submodule ℝ V} (hW : IsRotationBlockDecomposition T W)
    (hW' : IsRotationBlockDecomposition T W') :
    blockAngles T W = blockAngles T W' :=
  angles_eq_of_finrank hW hW' fun _ _ => rfl

/-- The torsion angles of a linear isometry `T`: the multiset of the angles of the blocks of a
decomposition of `V` into rotation blocks of `T`. It does not depend on the decomposition
(`IsRotationBlockDecomposition.blockAngles_eq_torsionAngles`). -/
def torsionAngles (T : V ≃ₗᵢ[ℝ] V) : Multiset ℝ :=
  blockAngles T (LinearIsometryEquiv.exists_isRotationBlock T).choose_spec.choose

private lemma isNormalForm_choose (T : V ≃ₗᵢ[ℝ] V) :
    IsRotationBlockDecomposition T
        (LinearIsometryEquiv.exists_isRotationBlock T).choose_spec.choose :=
  (LinearIsometryEquiv.exists_isRotationBlock T).choose_spec.choose_spec

/-- Every linear isometry has a decomposition into rotation blocks. -/
theorem exists_isRotationBlockDecomposition (T : V ≃ₗᵢ[ℝ] V) :
    ∃ (k : ℕ) (W : Fin k → Submodule ℝ V), T.IsRotationBlockDecomposition W :=
  ⟨_, _, isNormalForm_choose T⟩

/-- The torsion angles lie in `[0, π]`. -/
theorem mem_Icc_of_mem_torsionAngles {T : V ≃ₗᵢ[ℝ] V} {θ : ℝ} (h : θ ∈ T.torsionAngles) :
    θ ∈ Set.Icc 0 Real.pi :=
  (isNormalForm_choose T).angles_mem h

/-- **Multiplicities of the torsion angles.** For `θ ∈ [0, π]`, the multiplicity of `θ` in the
torsion angles of `T`, times `1` if `θ ∈ {0, π}` and `2` otherwise, is the dimension of the
kernel of `T ^ 2 - 2 cos θ • T + 1`. -/
theorem count_torsionAngles_mul (T : V ≃ₗᵢ[ℝ] V) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) :
    T.torsionAngles.count θ * (if θ = 0 ∨ θ = Real.pi then 1 else 2) =
      finrank ℝ (LinearMap.ker (T.toLinearMap ∘ₗ T.toLinearMap - (2 * Real.cos θ) • T.toLinearMap +
        LinearMap.id)) :=
  ((isNormalForm_choose T).finrank_ker hθ).symm

/-- **The torsion angles are well defined.** Every decomposition of `V` into rotation blocks of `T`
has the torsion angles of `T` as its multiset of block angles. -/
theorem IsRotationBlockDecomposition.blockAngles_eq_torsionAngles {T : V ≃ₗᵢ[ℝ] V} {k : ℕ}
    {W : Fin k → Submodule ℝ V}
    (hW : IsRotationBlockDecomposition T W) : blockAngles T W = torsionAngles T :=
  angles_eq_of_normalForm hW (isNormalForm_choose T)

/-- Conjugate linear isometries have the same torsion angles: if `S ∘ Q = Q ∘ T` for a linear
isometry `Q`, then `torsionAngles T = torsionAngles S`. -/
theorem torsionAngles_eq_of_conj {T S : V ≃ₗᵢ[ℝ] V} (Q : V ≃ₗᵢ[ℝ] V) (hQ : ∀ x, S (Q x) = Q (T x)) :
    torsionAngles T = torsionAngles S := by
  refine angles_eq_of_finrank (isNormalForm_choose T) (isNormalForm_choose S) fun θ _ => ?_
  have hker : LinearMap.ker (pOp S θ) =
      (LinearMap.ker (pOp T θ)).map (Q.toLinearEquiv : V →ₗ[ℝ] V) := by
    ext y
    rw [Submodule.mem_map_equiv, LinearMap.mem_ker, LinearMap.mem_ker]
    have hy : y = Q (Q.symm y) := (Q.apply_symm_apply y).symm
    have hcomm : pOp S θ y = Q (pOp T θ (Q.symm y)) := by
      conv_lhs => rw [hy]
      rw [pOp_apply, pOp_apply, hQ, hQ, map_add, map_sub, map_smul]
    rw [hcomm]
    change Q (pOp T θ (Q.symm y)) = 0 ↔ pOp T θ (Q.symm y) = 0
    exact ⟨fun h => Q.injective (h.trans Q.map_zero.symm), fun h => by rw [h, map_zero]⟩
  rw [hker, LinearEquiv.finrank_map_eq]

/-! ### Linear isometries with the same torsion angles are conjugate -/

private lemma IsRotationBlockDecomposition.gram_ne {T : V ≃ₗᵢ[ℝ] V} {k : ℕ}
    {W : Fin k → Submodule ℝ V}
    (h : IsRotationBlockDecomposition T W) {p q : Σ i : Fin k, Fin (finrank ℝ (W i))}
    (hpq : p.1 ≠ q.1) :
    ⟪T (h.collectedBasis p), h.collectedBasis q⟫ = 0 :=
  (h.1 _ _ hpq).inner_eq ((blockAngle_spec (h.2.2 p.1)).2.2.1 (h.collectedBasis_mem p))
    (h.collectedBasis_mem q)

private lemma IsRotationBlockDecomposition.gram_same {T : V ≃ₗᵢ[ℝ] V} {k : ℕ}
    {W : Fin k → Submodule ℝ V}
    (h : IsRotationBlockDecomposition T W) (i : Fin k) (a c : Fin (finrank ℝ (W i))) :
    ⟪T (h.collectedBasis ⟨i, a⟩), h.collectedBasis ⟨i, c⟩⟫ =
      blockRotEntry (rotationBlockAngle T (W i)) a c := by
  rw [h.collectedBasis_apply, h.collectedBasis_apply]
  exact h.blockBasis_gram i a c

private lemma card_fiber {k : ℕ} (f : Fin k → ℝ) (c : ℝ) :
    Fintype.card {i // f i = c} = Multiset.count c ((Finset.univ : Finset (Fin k)).val.map f) := by
  classical
  rw [Fintype.card_subtype, Multiset.count_map, ← Finset.filter_val, Finset.card_val]
  congr 1
  ext i; simp [eq_comm]

/-- Linear isometries with the same torsion angles are conjugate by a linear isometry. -/
theorem exists_conj_of_torsionAngles_eq {T S : V ≃ₗᵢ[ℝ] V}
    (hTS : torsionAngles T = torsionAngles S) :
    ∃ Q : V ≃ₗᵢ[ℝ] V, ∀ x, S (Q x) = Q (T x) := by
  classical
  set W := (LinearIsometryEquiv.exists_isRotationBlock T).choose_spec.choose
  set W' := (LinearIsometryEquiv.exists_isRotationBlock S).choose_spec.choose
  have hW : IsRotationBlockDecomposition T W := isNormalForm_choose T
  have hW' : IsRotationBlockDecomposition S W' := isNormalForm_choose S
  have hang : blockAngles T W = blockAngles S W' := hTS
  have hcard : ∀ c : ℝ, Fintype.card {i // rotationBlockAngle T (W i) = c} =
      Fintype.card {j // rotationBlockAngle S (W' j) = c} := fun c => by
    rw [card_fiber, card_fiber]
    exact congrArg (Multiset.count c) hang
  let σ := Equiv.ofFiberEquiv (f := fun i => rotationBlockAngle T (W i))
    (g := fun j => rotationBlockAngle S (W' j)) fun c => Fintype.equivOfCardEq (hcard c)
  have hσ : ∀ i, rotationBlockAngle S (W' (σ i)) = rotationBlockAngle T (W i) :=
    fun i => Equiv.ofFiberEquiv_map (f := fun i => rotationBlockAngle T (W i))
      (g := fun j => rotationBlockAngle S (W' j)) _ i
  have hdim : ∀ i, finrank ℝ (W i) = finrank ℝ (W' (σ i)) := fun i => by
    rw [(blockAngle_spec (hW.2.2 i)).2.1, (blockAngle_spec (hW'.2.2 (σ i))).2.1, hσ]
  let e := Equiv.sigmaCongr (β₁ := fun i => Fin (finrank ℝ (W i)))
    (β₂ := fun j => Fin (finrank ℝ (W' j))) σ fun i => finCongr (hdim i)
  let Q := hW.collectedBasis.equiv hW'.collectedBasis e
  refine ⟨Q, fun x => ?_⟩
  have hlin : S.toLinearMap ∘ₗ Q.toLinearMap = Q.toLinearMap ∘ₗ T.toLinearMap := by
    refine hW.collectedBasis.toBasis.ext fun p => ?_
    change S (Q (hW.collectedBasis.toBasis p)) = Q (T (hW.collectedBasis.toBasis p))
    rw [OrthonormalBasis.coe_toBasis]
    apply hW'.collectedBasis.repr.injective
    ext q
    obtain ⟨p', rfl⟩ := e.surjective q
    simp only [OrthonormalBasis.repr_apply_apply]
    have hQ : ∀ r, Q (hW.collectedBasis r) = hW'.collectedBasis (e r) := fun r =>
      hW.collectedBasis.equiv_apply_basis _ _ r
    rw [hQ p, ← hQ p', Q.inner_map_map, hQ p', real_inner_comm (S _), real_inner_comm (T _)]
    rcases p with ⟨i, a⟩
    rcases p' with ⟨i', c⟩
    change ⟪S (hW'.collectedBasis ⟨σ i, finCongr (hdim i) a⟩),
        hW'.collectedBasis ⟨σ i', finCongr (hdim i') c⟩⟫ =
      ⟪T (hW.collectedBasis ⟨i, a⟩), hW.collectedBasis ⟨i', c⟩⟫
    by_cases hii : i = i'
    · subst hii
      rw [hW'.gram_same, hW.gram_same, hσ]
      rfl
    · rw [hW'.gram_ne (fun e' => hii (σ.injective e')), hW.gram_ne hii]
  exact congrArg (fun F : V →ₗ[ℝ] V => F x) hlin

/-- **Conjugacy classes of orthogonal transformations.** Two linear isometries `T`, `S` of a
finite-dimensional real inner product space have the same torsion angles if and only if
`S ∘ Q = Q ∘ T` for some linear isometry `Q`. -/
theorem torsionAngles_eq_iff_exists_conj (T S : V ≃ₗᵢ[ℝ] V) :
    torsionAngles T = torsionAngles S ↔ ∃ Q : V ≃ₗᵢ[ℝ] V, ∀ x, S (Q x) = Q (T x) :=
  ⟨exists_conj_of_torsionAngles_eq, fun ⟨Q, hQ⟩ => torsionAngles_eq_of_conj Q hQ⟩

/-- **Conjugacy classes of orthogonal transformations**, with Mathlib's `IsConj` in the group
`V ≃ₗᵢ[ℝ] V`: two linear isometries have the same torsion angles if and only if they are
conjugate. -/
theorem torsionAngles_eq_iff_isConj (T S : V ≃ₗᵢ[ℝ] V) :
    torsionAngles T = torsionAngles S ↔ IsConj T S := by
  rw [torsionAngles_eq_iff_exists_conj, isConj_iff]
  refine exists_congr fun Q ↦ ⟨fun h ↦ ?_, fun h x ↦ ?_⟩
  · ext x
    simp only [coe_mul, coe_inv, Function.comp_apply]
    rw [← h, apply_symm_apply]
  · rw [← h]
    simp only [coe_mul, coe_inv, Function.comp_apply, symm_apply_apply]

/-! ### Conjugacy of `T` and `T⁻¹` -/

/-- A rotation block of `T` is a rotation block of `T⁻¹`. -/
theorem IsRotationBlock.symm {T : V ≃ₗᵢ[ℝ] V} {W : Submodule ℝ V} (h : T.IsRotationBlock W) :
    T.symm.IsRotationBlock W := by
  obtain ⟨hinv, ⟨hdim, ε, hε, hTε⟩ | ⟨e₁, e₂, θ, hθ0, hθπ, h1, h2, h12, hW, hT1, hT2⟩⟩ := h
  · refine ⟨mapsTo_symm T hinv, Or.inl ⟨hdim, ε, hε, fun w hw => ?_⟩⟩
    have hεsq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    apply T.injective
    rw [LinearIsometryEquiv.apply_symm_apply, map_smul, hTε w hw, smul_smul, hεsq, one_smul]
  · refine ⟨mapsTo_symm T hinv, Or.inr ⟨e₁, -e₂, θ, hθ0, hθπ, h1, by rw [norm_neg, h2],
      by rw [inner_neg_right, h12, neg_zero], ?_, ?_, ?_⟩⟩
    · rw [hW]
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro x (hx | hx) <;> rw [Set.mem_singleton_iff.mp hx] <;> rw [SetLike.mem_coe]
        · exact Submodule.subset_span (by simp)
        · rw [← neg_neg e₂]
          exact Submodule.neg_mem _ (Submodule.subset_span (by simp))
      · rw [Submodule.span_le]
        rintro x (hx | hx) <;> rw [Set.mem_singleton_iff.mp hx] <;> rw [SetLike.mem_coe]
        · exact Submodule.subset_span (by simp)
        · exact Submodule.neg_mem _ (Submodule.subset_span (by simp))
    · have hsc := Real.sin_sq_add_cos_sq θ
      apply T.injective
      rw [LinearIsometryEquiv.apply_symm_apply, map_add, map_smul, map_smul, map_neg, hT1, hT2]
      linear_combination (norm := module) hsc • (-e₁)
    · have hsc := Real.sin_sq_add_cos_sq θ
      apply T.injective
      rw [LinearIsometryEquiv.apply_symm_apply, map_add, map_smul, map_smul, map_neg, hT1, hT2]
      linear_combination (norm := module) hsc • e₂

private lemma exists_unit_mem {T : V ≃ₗᵢ[ℝ] V} {W : Submodule ℝ V} (h : T.IsRotationBlock W) :
    ∃ u ∈ W, ‖u‖ = 1 := by
  have hpos : 0 < finrank ℝ W := by rw [(blockAngle_spec h).2.1]; exact blockDim_pos _
  obtain ⟨w₀, hw₀, hw₀ne⟩ : ∃ w ∈ W, w ≠ 0 := by
    by_contra hno
    push Not at hno
    have : W = ⊥ := (Submodule.eq_bot_iff W).mpr hno
    rw [this, finrank_bot] at hpos
    exact lt_irrefl 0 hpos
  exact ⟨‖w₀‖⁻¹ • w₀, W.smul_mem _ hw₀, by
    simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀ne)]⟩

/-- A rotation block of `T` has the same angle for `T` and for `T⁻¹`. -/
theorem rotationBlockAngle_symm {T : V ≃ₗᵢ[ℝ] V} {W : Submodule ℝ V} (h : T.IsRotationBlock W) :
    rotationBlockAngle T.symm W = rotationBlockAngle T W := by
  obtain ⟨u, hu, hu1⟩ := exists_unit_mem h
  have h' := IsRotationBlock.symm h
  refine Real.injOn_cos (blockAngle_spec h').1 (blockAngle_spec h).1 ?_
  rw [cos_rotationBlockAngle h' hu hu1, cos_rotationBlockAngle h hu hu1,
    ← real_inner_comm (T.symm u) u, ← LinearIsometryEquiv.inner_map_eq_flip]

/-- `T` and `T⁻¹` have the same torsion angles. -/
theorem torsionAngles_symm (T : V ≃ₗᵢ[ℝ] V) : torsionAngles T.symm = torsionAngles T := by
  have hW := isNormalForm_choose T
  have hW' : IsRotationBlockDecomposition T.symm
      (LinearIsometryEquiv.exists_isRotationBlock T).choose_spec.choose :=
    ⟨hW.1, hW.2.1, fun i => IsRotationBlock.symm (hW.2.2 i)⟩
  rw [← IsRotationBlockDecomposition.blockAngles_eq_torsionAngles hW',
      ← IsRotationBlockDecomposition.blockAngles_eq_torsionAngles hW, blockAngles, blockAngles]
  congr 1
  funext i
  exact rotationBlockAngle_symm (hW.2.2 i)

/-- Every linear isometry `T` is conjugate to its inverse by a linear isometry. -/
theorem exists_conj_symm (T : V ≃ₗᵢ[ℝ] V) : ∃ Q : V ≃ₗᵢ[ℝ] V, ∀ x, T (Q x) = Q (T.symm x) :=
  exists_conj_of_torsionAngles_eq (torsionAngles_symm T)

/-- Every linear isometry `T` is conjugate to `T⁻¹` in the group `V ≃ₗᵢ[ℝ] V`. -/
theorem isConj_inv (T : V ≃ₗᵢ[ℝ] V) : IsConj T T⁻¹ :=
  (torsionAngles_eq_iff_isConj T T⁻¹).1 (torsionAngles_symm T).symm

end LinearIsometryEquiv
