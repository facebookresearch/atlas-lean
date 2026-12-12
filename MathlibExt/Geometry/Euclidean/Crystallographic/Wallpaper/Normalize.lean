/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Euclidean.Crystallographic.Wallpaper.IntegralGroup

/-!
# Normalizing a plane crystallographic group to the integral model

Every crystallographic group of isometries of the plane is conjugate, by a linear automorphism of
`E 2`, to an integral group: one whose translations are exactly `ℤ²`, whose linear parts are
integer matrices and whose point group is finite.

The conjugating map sends a `ℤ`-basis of the translation lattice of the group to the standard
basis of `E 2`. It maps the translation lattice onto `ℤ²`, and since the linear parts of the group
preserve the translation lattice, the linear parts of the conjugate group preserve `ℤ²` and so are
integer matrices.

* `MathlibExt.Geometry.Wallpaper.exists_eq_intLinear`: a linear automorphism of `E 2` that maps
  `ℤ²` into itself, as does its inverse, is `intLinear A` for some `A ∈ GL₂(ℤ)`.
* `MathlibExt.Geometry.Wallpaper.exists_affConj_isIntegralGroup`: the group of affine maps of a
  crystallographic group of isometries of the plane is conjugate to an integral group.
-/

@[expose] public section

noncomputable section

open MathlibExt.Geometry.CrystallographicShared Module

namespace MathlibExt.Geometry.Wallpaper

/-- The coordinates of the image of `x` under a linear endomorphism `f` of `E 2`, in terms of the
images of the standard basis vectors. -/
theorem linearMap_apply_eq_sum (f : E 2 →ₗ[ℝ] E 2) (x : E 2) (i : Fin 2) :
    f x i = ∑ j, f (EuclideanSpace.single j 1) i * x j := by
  have hx : x = x 0 • EuclideanSpace.single 0 1 + x 1 • EuclideanSpace.single 1 1 := by
    ext k
    fin_cases k <;> simp
  conv_lhs => rw [hx]
  simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_two]
  ring

/-- A linear automorphism of `E 2` that maps `ℤ²` into itself, and whose inverse does too, has an
integer matrix with integer inverse. -/
theorem exists_eq_intLinear (f : E 2 ≃ₗ[ℝ] E 2) (hf : ∀ v ∈ intLattice, f v ∈ intLattice)
    (hf' : ∀ v ∈ intLattice, f.symm v ∈ intLattice) : ∃ A : GL (Fin 2) ℤ, f = intLinear A := by
  have hs (j : Fin 2) : EuclideanSpace.single j (1 : ℝ) ∈ intLattice := fun i ↦
    ⟨if i = j then 1 else 0, by by_cases h : i = j <;> simp [PiLp.single_apply, h]⟩
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin 2) (Fin 2) ℤ,
      ∀ i j, f (EuclideanSpace.single j 1) i = M i j :=
    ⟨fun i j ↦ (hf _ (hs j) i).choose, fun i j ↦ (hf _ (hs j) i).choose_spec⟩
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin 2) (Fin 2) ℤ,
      ∀ i j, f.symm (EuclideanSpace.single j 1) i = N i j :=
    ⟨fun i j ↦ (hf' _ (hs j) i).choose, fun i j ↦ (hf' _ (hs j) i).choose_spec⟩
  -- A linear map with integer values on the standard basis acts by the integer matrix.
  have key (g : E 2 ≃ₗ[ℝ] E 2) (P : Matrix (Fin 2) (Fin 2) ℤ)
      (hP : ∀ i j, g (EuclideanSpace.single j 1) i = P i j) (x : E 2) (i : Fin 2) :
      g x i = ∑ j, (P i j : ℝ) * x j := by
    have h := linearMap_apply_eq_sum g.toLinearMap x i
    simp only [LinearEquiv.coe_coe] at h
    simp only [h, hP]
  have hMN : M * N = 1 := by
    ext i j
    have h := key f M hM (f.symm (EuclideanSpace.single j 1)) i
    simp only [f.apply_symm_apply, hN, PiLp.single_apply] at h
    rw [Matrix.mul_apply, Matrix.one_apply]
    split_ifs at h ⊢ <;> exact_mod_cast h.symm
  have hNM : N * M = 1 := by
    ext i j
    have h := key f.symm N hN (f (EuclideanSpace.single j 1)) i
    simp only [f.symm_apply_apply, hM, PiLp.single_apply] at h
    rw [Matrix.mul_apply, Matrix.one_apply]
    split_ifs at h ⊢ <;> exact_mod_cast h.symm
  refine ⟨⟨M, N, hMN, hNM⟩, LinearEquiv.ext fun x ↦ ?_⟩
  ext i
  rw [key f M hM x i, intLinear_apply]

/-- Conjugating a translation by an affine automorphism gives the translation by the image of the
vector under the linear part. -/
theorem mul_constVAdd_mul_inv {d : ℕ} (g : AffineGroup d) (v : E d) :
    g * AffineEquiv.constVAdd ℝ (E d) v * g⁻¹ = AffineEquiv.constVAdd ℝ (E d) (g.linear v) := by
  refine AffineEquiv.ext fun x ↦ ?_
  change g (v +ᵥ g.symm x) = g.linear v +ᵥ x
  rw [g.map_vadd, g.apply_symm_apply]

/-- **Normalization to the integral model.** The group of affine maps of a crystallographic group
of isometries of the plane is conjugate, by an affine automorphism, to an integral group. -/
theorem exists_affConj_isIntegralGroup {G : Subgroup (EuclideanIsom 2)}
    (hG : IsCrystallographicGroup G) :
    ∃ Γ : Subgroup (AffineGroup 2), IsIntegralGroup Γ ∧ AffConj (toAff G) Γ := by
  have hG' := (isCrystallographicGroup_iff G).1 hG
  have := hG'.discreteTopology
  have := hG'.isZLattice
  set L := AffineIsometryEquiv.translationLattice G with hL
  -- A `ℤ`-basis of the translation lattice, which is also an `ℝ`-basis of `E 2`.
  have hcard : Fintype.card (Free.ChooseBasisIndex ℤ L) = 2 := by
    rw [← finrank_eq_card_chooseBasisIndex, hG'.finrank_eq, finrank_euclideanSpace_fin]
  let b₀ : Basis (Fin 2) ℤ L :=
    (Free.chooseBasis ℤ L).reindex (Fintype.equivFinOfCardEq hcard)
  let b : Basis (Fin 2) ℝ (E 2) := b₀.ofZLatticeBasis ℝ L
  have hspan : Submodule.span ℤ (Set.range b) = L := b₀.ofZLatticeBasis_span ℝ L
  -- The linear automorphism taking coordinates in `b`; it maps `L` onto `ℤ²`.
  let T : E 2 ≃ₗ[ℝ] E 2 := b.equivFun.trans (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm
  have hT (w : E 2) : T w ∈ intLattice ↔ w ∈ L := by
    rw [← hspan, b.mem_span_iff_repr_mem ℤ]
    refine forall_congr' fun i ↦ ?_
    change (∃ n : ℤ, b.repr w i = n) ↔ _
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, by simp [hn]⟩, fun ⟨n, hn⟩ ↦ ⟨n, by rw [← hn]; simp⟩⟩
  let φ : AffineGroup 2 := T.toAffineEquiv
  refine ⟨conjBy φ (toAff G), ?_, φ, rfl⟩
  -- The translations of the conjugate group are exactly `ℤ²`.
  have hw (w : E 2) : AffineEquiv.constVAdd ℝ (E 2) w ∈ toAff G ↔ w ∈ L := by
    rw [hL, AffineIsometryEquiv.mem_translationLattice]
    constructor
    · rintro ⟨k, hk, hkw⟩
      rwa [show AffineIsometryEquiv.constVAdd ℝ (E 2) w = k from
        AffineIsometryEquiv.ext fun x ↦ (congrArg (fun f : AffineGroup 2 ↦ f x) hkw).symm]
    · intro h
      exact ⟨_, h, rfl⟩
  have htrans (v : E 2) :
      AffineEquiv.constVAdd ℝ (E 2) v ∈ conjBy φ (toAff G) ↔ v ∈ intLattice := by
    have hc : φ⁻¹ * AffineEquiv.constVAdd ℝ (E 2) v * φ =
        AffineEquiv.constVAdd ℝ (E 2) (T.symm v) := by
      refine AffineEquiv.ext fun x ↦ ?_
      change T.symm (v +ᵥ T x) = T.symm v +ᵥ x
      simp [vadd_eq_add]
    rw [mem_conjBy, hc, hw, ← hT, LinearEquiv.apply_symm_apply]
  -- Linear parts of the conjugate group preserve `ℤ²`.
  have hlin (g : AffineGroup 2) (hg : g ∈ conjBy φ (toAff G)) (v : E 2) (hv : v ∈ intLattice) :
      g.linear v ∈ intLattice := by
    rw [← htrans, ← mul_constVAdd_mul_inv]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hg ((htrans v).2 hv)) (Subgroup.inv_mem _ hg)
  refine ⟨fun g hg ↦ exists_eq_intLinear g.linear (hlin g hg) fun v hv ↦ ?_, htrans, ?_⟩
  · have h := hlin g⁻¹ (Subgroup.inv_mem _ hg) v hv
    rwa [AffineEquiv.inv_def, AffineEquiv.linear_symm] at h
  -- The point group embeds in the finite point group of `G`, conjugated by `T`.
  · have hfin : (AffineIsometryEquiv.pointGroup G : Set (E 2 ≃ₗᵢ[ℝ] E 2)).Finite :=
      Set.finite_coe_iff.mp hG'.finite_pointGroup
    let S : Set (E 2 ≃ₗ[ℝ] E 2) :=
      (fun B : E 2 ≃ₗᵢ[ℝ] E 2 ↦ T.symm.trans (B.toLinearEquiv.trans T)) ''
        (AffineIsometryEquiv.pointGroup G : Set (E 2 ≃ₗᵢ[ℝ] E 2))
    have hS : S.Finite := hfin.image _
    refine (hS.preimage intLinearHom_injective.injOn).subset fun A hA ↦ ?_
    obtain ⟨g, hg, hgA⟩ := mem_pointGroup.1 hA
    obtain ⟨k, hk, hkg⟩ := mem_conjBy.1 hg
    have hgk : g = φ * toAffHom k * φ⁻¹ := by
      rw [hkg]
      group
    refine ⟨k.linearIsometryEquiv, ⟨k, hk, rfl⟩, ?_⟩
    change T.symm.trans (k.linearIsometryEquiv.toLinearEquiv.trans T) = intLinearHom A
    rw [intLinearHom_apply, ← hgA, hgk]
    rfl

end MathlibExt.Geometry.Wallpaper
