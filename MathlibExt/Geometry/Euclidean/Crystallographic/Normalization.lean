/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Euclidean.Crystallographic.Basic
public import MathlibExt.Geometry.Euclidean.Crystallographic.FullScaleLattice

/-!
# Normalizing lattices preserved by groups of isometries

Let `L` be a discrete `ℤ`-submodule spanning a finite-dimensional real inner product space `E`, and
`P` a set of linear isometries of `E` mapping `L` into itself. This file proves that some linear
automorphism `T` of `E` commuting with every element of `P` sends `L` to a full-scale lattice
containing a basis of `E` made of unit vectors
(`Submodule.exists_linearEquiv_normalized_of_discreteTopology`; for full-scale `L`,
`Submodule.IsFullScale.exists_linearEquiv_normalized`).

* `Submodule.orthogonalScaling U t`: the linear map that is the identity on a subspace `U` and
  multiplication by `t` on its orthogonal complement. It commutes with every linear isometry `A`
  mapping `U` onto itself (`U.map A = U`; `Submodule.orthogonalScaling_map_comm`).
* `Submodule.unitSpan L`: the span of the vectors of norm `1` of `L`. It is mapped onto itself by
  every linear isometry mapping `L` into itself (`Submodule.map_unitSpan`).
* `Submodule.IsFullScale.exists_orthogonalScaling`: if `L` is full-scale and spans `E` but its unit
  vectors do not span `E`, then scaling the orthogonal complement of their span by some `t ∈ (0, 1]`
  keeps the lattice full-scale and produces a unit vector outside that span. In the proof, `t` is
  the least factor keeping the lattice full-scale. It is positive because, by a packing argument,
  some lattice vector outside the span has orthogonal projection onto the span of norm less than `1`
  (`Submodule.IsFullScale.exists_norm_starProjection_lt_one`).
* Rescaling `L` to make it full-scale and iterating this step at most `dim E` times gives
  the normalization (`Submodule.exists_linearEquiv_normalized_of_discreteTopology`).
* `AffineIsometryEquiv.IsCrystallographic.exists_normalized`: hence every crystallographic group is
  isomorphic to one whose translation lattice is full-scale and contains a basis of `E` made of unit
  vectors. The isomorphism sends `f` to `AffineIsometryEquiv.conjLinear T f`, which has the linear
  part of `f` and the translation part `T (f 0)`; it is `T ∘ f ∘ T⁻¹` because `T` commutes with the
  point group (`AffineIsometryEquiv.conjLinear_apply_apply`).

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, Graduate Texts in Mathematics 149,
  3rd ed., Springer, 2019, Chapter 7, §7.5 (normalization of crystallographic groups).
* Adapted from Lean code by co-author Tsutomu Okano (toskua), his original work, which is not
  publicly available.
-/

@[expose] public section

open Module Set Filter Topology

open scoped RealInnerProductSpace

open InnerProductSpace (packingBound)

noncomputable section

namespace Submodule

/-! ### Scaling the orthogonal complement of a subspace -/

section OrthogonalScaling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (U : Submodule ℝ E)
  [U.HasOrthogonalProjection]

/-- The linear map that is the identity on `U` and multiplication by `t` on its orthogonal
complement: `x ↦ P x + t • (x - P x)`, where `P` is the orthogonal projection onto `U`. -/
def orthogonalScaling (t : ℝ) : E →L[ℝ] E :=
  U.starProjection + t • (ContinuousLinearMap.id ℝ E - U.starProjection)

theorem orthogonalScaling_apply (t : ℝ) (x : E) :
    U.orthogonalScaling t x = U.starProjection x + t • (x - U.starProjection x) :=
  rfl

theorem orthogonalScaling_of_mem (t : ℝ) {x : E} (hx : x ∈ U) : U.orthogonalScaling t x = x := by
  rw [orthogonalScaling_apply, starProjection_eq_self_iff.2 hx, sub_self, smul_zero, add_zero]

theorem orthogonalScaling_one (x : E) : U.orthogonalScaling 1 x = x := by
  rw [orthogonalScaling_apply, one_smul, add_sub_cancel]

theorem starProjection_orthogonalScaling (t : ℝ) (x : E) :
    U.starProjection (U.orthogonalScaling t x) = U.starProjection x := by
  have h : U.starProjection (x - U.starProjection x) = 0 := by
    rw [starProjection_apply_eq_zero_iff]
    exact sub_starProjection_mem_orthogonal x
  rw [orthogonalScaling_apply, map_add, map_smul, h, smul_zero, add_zero,
    starProjection_eq_self_iff.2 (U.starProjection_apply_mem x)]

theorem orthogonalScaling_orthogonalScaling (s t : ℝ) (x : E) :
    U.orthogonalScaling s (U.orthogonalScaling t x) = U.orthogonalScaling (s * t) x := by
  rw [orthogonalScaling_apply U s, starProjection_orthogonalScaling, orthogonalScaling_apply U t,
    orthogonalScaling_apply U (s * t), add_sub_cancel_left, smul_smul]

theorem norm_orthogonalScaling_sq (t : ℝ) (x : E) :
    ‖U.orthogonalScaling t x‖ ^ 2 =
      ‖U.starProjection x‖ ^ 2 + t ^ 2 * ‖x - U.starProjection x‖ ^ 2 := by
  have h : ⟪U.starProjection x, x - U.starProjection x⟫ = 0 := by
    rw [real_inner_comm]
    exact starProjection_inner_eq_zero x _ (U.starProjection_apply_mem x)
  rw [orthogonalScaling_apply, norm_add_sq_real, real_inner_smul_right, h, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  ring

theorem mul_norm_le_norm_orthogonalScaling {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (x : E) :
    t * ‖x‖ ≤ ‖U.orthogonalScaling t x‖ := by
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have h := norm_sq_eq_add_norm_sq_starProjection x U
  rw [starProjection_orthogonal_val] at h
  refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 ?_
  rw [norm_orthogonalScaling_sq, mul_pow, h]
  nlinarith [sq_nonneg ‖U.starProjection x‖, sq_nonneg ‖x - U.starProjection x‖]

theorem norm_orthogonalScaling_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x : E) :
    ‖U.orthogonalScaling s x‖ ≤ ‖U.orthogonalScaling t x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_orthogonalScaling_sq, norm_orthogonalScaling_sq]
  have : s ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hs hst 2
  nlinarith [sq_nonneg ‖x - U.starProjection x‖]

theorem continuous_orthogonalScaling_apply (x : E) :
    Continuous fun t ↦ U.orthogonalScaling t x := by
  change Continuous fun t : ℝ ↦ U.starProjection x + t • (x - U.starProjection x)
  fun_prop

theorem orthogonalScaling_mem_iff {t : ℝ} (ht : t ≠ 0) {x : E} :
    U.orthogonalScaling t x ∈ U ↔ x ∈ U := by
  constructor
  · intro h
    have h1 := starProjection_eq_self_iff.2 h
    rw [starProjection_orthogonalScaling, orthogonalScaling_apply, left_eq_add,
      smul_eq_zero] at h1
    rw [← starProjection_eq_self_iff]
    exact (sub_eq_zero.1 (h1.resolve_left ht)).symm
  · intro h
    rw [orthogonalScaling_of_mem U t h]
    exact h

/-- For `t ≠ 0`, `U.orthogonalScaling t` as a linear automorphism, with inverse
`U.orthogonalScaling t⁻¹`. -/
def orthogonalScalingEquiv {t : ℝ} (ht : t ≠ 0) : E ≃ₗ[ℝ] E where
  toLinearMap := (U.orthogonalScaling t).toLinearMap
  invFun := U.orthogonalScaling t⁻¹
  left_inv x := by
    change U.orthogonalScaling t⁻¹ (U.orthogonalScaling t x) = x
    rw [orthogonalScaling_orthogonalScaling, inv_mul_cancel₀ ht, orthogonalScaling_one]
  right_inv x := by
    change U.orthogonalScaling t (U.orthogonalScaling t⁻¹ x) = x
    rw [orthogonalScaling_orthogonalScaling, mul_inv_cancel₀ ht, orthogonalScaling_one]

theorem orthogonalScalingEquiv_apply {t : ℝ} (ht : t ≠ 0) (x : E) :
    U.orthogonalScalingEquiv ht x = U.orthogonalScaling t x :=
  rfl

/-- `U.orthogonalScaling t` commutes with every linear isometry `A` mapping `U` onto itself
(`U.map A = U`). -/
theorem orthogonalScaling_map_comm (A : E ≃ₗᵢ[ℝ] E)
    (hA : U.map (A.toLinearEquiv : E →ₗ[ℝ] E) = U) (t : ℝ) (x : E) :
    U.orthogonalScaling t (A x) = A (U.orthogonalScaling t x) := by
  have h : U.starProjection (A x) = A (U.starProjection x) := by
    have := starProjection_map_apply A U (A x)
    simp only [hA, LinearIsometryEquiv.symm_apply_apply] at this
    exact this
  rw [orthogonalScaling_apply, orthogonalScaling_apply, h, map_add, map_smul, map_sub]

end OrthogonalScaling

end Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Submodule

/-! ### Unit vectors of lattices -/

variable {L : Submodule ℤ E}

/-- The span of the vectors of norm `1` of `L`. -/
def unitSpan (L : Submodule ℤ E) : Submodule ℝ E :=
  Submodule.span ℝ {v | v ∈ L ∧ ‖v‖ = 1}

/-- A linear isometry mapping `L` into itself maps the span of the unit vectors of `L` onto
itself. -/
theorem map_unitSpan (A : E ≃ₗᵢ[ℝ] E) (hA : ∀ v ∈ L, A v ∈ L) :
    (unitSpan L).map (A.toLinearEquiv : E →ₗ[ℝ] E) = unitSpan L := by
  have hle : (unitSpan L).map (A.toLinearEquiv : E →ₗ[ℝ] E) ≤ unitSpan L := by
    rw [unitSpan, Submodule.map_span_le]
    rintro v ⟨hv, hv1⟩
    exact Submodule.subset_span ⟨hA v hv, by simpa using hv1⟩
  exact Submodule.eq_of_le_of_finrank_eq hle (LinearEquiv.finrank_map_eq _ _)

/-- If the unit vectors of `L` span `E`, some of them form a basis of `E`. -/
theorem exists_basis_of_unitSpan_eq_top (h : unitSpan L = ⊤) :
    ∃ u : Basis (Fin (finrank ℝ E)) ℝ E, ∀ i, u i ∈ L ∧ ‖u i‖ = 1 := by
  obtain ⟨s, hsS, hss, hli⟩ := exists_linearIndependent ℝ {v | v ∈ L ∧ ‖v‖ = 1}
  let b := Basis.mk hli (by rw [Subtype.range_coe, hss]; exact h.ge)
  have : Finite s := hli.finite
  have := Fintype.ofFinite s
  let u := b.reindex (Fintype.equivFinOfCardEq (finrank_eq_card_basis b).symm)
  refine ⟨u, fun i ↦ ?_⟩
  have hmem : u i ∈ s := by
    simp only [u, Basis.reindex_apply, b, Basis.mk_apply]
    exact Subtype.mem _
  exact hsS hmem

end Submodule

namespace Submodule.IsFullScale

/-! ### Unit vectors of full-scale lattices -/

variable {L : Submodule ℤ E}

/-- A full-scale lattice has finitely many vectors of norm at most `R`. -/
theorem finite_setOf_norm_le (hL : L.IsFullScale) (R : ℝ) :
    {v | v ∈ L ∧ ‖v‖ ≤ R}.Finite := by
  by_contra hinf
  obtain ⟨t, hts, htcard⟩ := Set.Infinite.exists_subset_card_eq hinf
    (packingBound (finrank ℝ E) R + 1)
  have h := t.card_le_of_one_le_dist (R := R) (fun x hx ↦ (hts hx).2) fun x hx y hy hxy ↦ by
    rw [dist_eq_norm]
    exact hL _ (L.sub_mem (hts hx).1 (hts hy).1) (sub_ne_zero.2 hxy)
  omega

/-- If the unit vectors of a full-scale lattice spanning `E` do not span `E`, some lattice vector
outside their span has orthogonal projection onto it of norm less than `1`. -/
theorem exists_norm_starProjection_lt_one (hL : L.IsFullScale)
    (hspan : Submodule.span ℝ (L : Set E) = ⊤) (hU : unitSpan L ≠ ⊤) :
    ∃ w ∈ L, w ∉ unitSpan L ∧ ‖(unitSpan L).starProjection w‖ < 1 := by
  classical
  set U := unitSpan L
  -- The finite family of unit vectors of `L`.
  have hfin : {v | v ∈ L ∧ ‖v‖ = 1}.Finite :=
    (finite_setOf_norm_le hL 1).subset fun v hv ↦ ⟨hv.1, hv.2.le⟩
  have := hfin.fintype
  set S := {v | v ∈ L ∧ ‖v‖ = 1}
  let w : S → E := Subtype.val
  have hwU : Submodule.span ℝ (range w) = U := by
    simp only [w, Subtype.range_coe_subtype, U, unitSpan, S, ofPred_mem_eq]
  have hspanU : Submodule.span ℤ (range w) ≤ L :=
    Submodule.span_le.2 (by rintro _ ⟨v, rfl⟩; exact v.2.1)
  -- A lattice vector outside `U`.
  obtain ⟨v, hvL, hvU⟩ : ∃ v ∈ L, v ∉ U := by
    by_contra h
    push Not at h
    exact hU (eq_top_iff.2 (hspan ▸ Submodule.span_le.2 h))
  set B := packingBound (finrank ℝ E) (Fintype.card S / 2)
  -- Reduce the projections of the multiples of `v` modulo the integer span of the unit vectors.
  have hred (k : Fin (B + 1)) : ∃ z ∈ Submodule.span ℤ (range w),
      ‖U.starProjection ((k : ℕ) • v) - z‖ ≤ Fintype.card S / 2 :=
    exists_mem_span_int_norm_sub_le w (fun s ↦ s.2.2.le) (by
      rw [hwU]
      exact U.starProjection_apply_mem _)
  choose z hz hzle using hred
  let r : Fin (B + 1) → E := fun k ↦ U.starProjection ((k : ℕ) • v) - z k
  -- Two of the reduced points are at distance less than `1`.
  obtain ⟨k, l, hkl, hd⟩ : ∃ k l : Fin (B + 1), (l : ℕ) < k ∧ dist (r k) (r l) < 1 := by
    by_contra h
    push Not at h
    have hsep (k l : Fin (B + 1)) (hkl : k ≠ l) : 1 ≤ dist (r k) (r l) := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkl) with h' | h'
      · rw [dist_comm]; exact h l k h'
      · exact h k l h'
    have hinj : Function.Injective r := fun k l hkl ↦ by
      by_contra hne
      have := hsep k l hne
      rw [hkl, dist_self] at this
      norm_num at this
    have hcard := (Finset.univ.image r).card_le_of_one_le_dist (R := Fintype.card S / 2)
      (by simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
        forall_apply_eq_imp_iff]; exact hzle)
      (by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
          forall_apply_eq_imp_iff]
        exact fun k l h ↦ hsep k l fun h' ↦ h (h' ▸ rfl))
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  have hzU (k : Fin (B + 1)) : z k ∈ U := by
    rw [← hwU]
    exact Submodule.span_le_restrictScalars ℤ ℝ _ (hz k)
  refine ⟨((k : ℕ) - l) • v - (z k - z l), L.sub_mem (nsmul_mem hvL _)
    (hspanU (Submodule.sub_mem _ (hz k) (hz l))), fun hmem ↦ ?_, ?_⟩
  · -- The vector is not in `U`, since `(k - l) • v` is not.
    have h1 : ((k : ℕ) - l) • v ∈ U := by
      have := U.add_mem hmem (U.sub_mem (hzU k) (hzU l))
      rwa [sub_add_cancel] at this
    apply hvU
    have hpos : ((((k : ℕ) - l : ℕ)) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.sub_pos_of_lt hkl).ne'
    have h2 := U.smul_mem ((((k : ℕ) - l : ℕ)) : ℝ)⁻¹ h1
    rwa [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hpos, one_smul] at h2
  · have hproj : U.starProjection (((k : ℕ) - l) • v - (z k - z l)) = r k - r l := by
      have h1 : ((k : ℕ) - l) • v = (k : ℕ) • v - (l : ℕ) • v := by
        rw [eq_sub_iff_add_eq, ← add_nsmul, Nat.sub_add_cancel hkl.le]
      simp only [r]
      rw [h1, map_sub, map_sub, map_nsmul, map_nsmul, Submodule.starProjection_eq_self_iff.2
        (U.sub_mem (hzU k) (hzU l))]
      abel
    rw [hproj, ← dist_eq_norm]
    exact hd

/-- If `L` is full-scale and spans `E` but its unit vectors do not span `E`, then for some
`t ∈ (0, 1]`, the map `(unitSpan L).orthogonalScaling t` keeps `L` full-scale and sends a lattice
vector outside `unitSpan L` to a unit vector. -/
theorem exists_orthogonalScaling (hL : L.IsFullScale) (hspan : Submodule.span ℝ (L : Set E) = ⊤)
    (hU : unitSpan L ≠ ⊤) :
    ∃ t, 0 < t ∧ t ≤ 1 ∧ (∀ v ∈ L, v ≠ 0 → 1 ≤ ‖(unitSpan L).orthogonalScaling t v‖) ∧
      ∃ v ∈ L, v ∉ unitSpan L ∧ ‖(unitSpan L).orthogonalScaling t v‖ = 1 := by
  set U := unitSpan L
  obtain ⟨w, hwL, hwU, hw1⟩ := exists_norm_starProjection_lt_one hL hspan hU
  have hw0 : w ≠ 0 := fun h ↦ hwU (h ▸ U.zero_mem)
  set a := ‖U.starProjection w‖
  set b := ‖w - U.starProjection w‖
  have ha : a ^ 2 < 1 := by nlinarith [norm_nonneg (U.starProjection w)]
  -- A factor `t₀ > 0` for which the image of `w` is shorter than `1`.
  set t₀ := min 1 ((1 - a ^ 2) / (2 * (b ^ 2 + 1)))
  have ht₀ : 0 < t₀ := lt_min one_pos (div_pos (by linarith) (by positivity))
  have ht₀1 : t₀ ≤ 1 := min_le_left _ _
  have hw₀ : ‖U.orthogonalScaling t₀ w‖ < 1 := by
    have h1 : t₀ ^ 2 * b ^ 2 < 1 - a ^ 2 := by
      have h2 : t₀ ≤ (1 - a ^ 2) / (2 * (b ^ 2 + 1)) := min_le_right _ _
      have h3 : t₀ ^ 2 * b ^ 2 ≤ t₀ * b ^ 2 := by
        gcongr
        nlinarith
      have h4 : t₀ * b ^ 2 ≤ (1 - a ^ 2) / (2 * (b ^ 2 + 1)) * b ^ 2 := by gcongr
      have h5 : (1 - a ^ 2) / (2 * (b ^ 2 + 1)) * b ^ 2 < 1 - a ^ 2 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [sq_nonneg b]
      linarith
    have h6 := U.norm_orthogonalScaling_sq t₀ w
    nlinarith [norm_nonneg (U.orthogonalScaling t₀ w)]
  -- The set of admissible factors.
  set S := {t : ℝ | 0 ≤ t ∧ ∀ v ∈ L, v ≠ 0 → 1 ≤ ‖U.orthogonalScaling t v‖}
  have hS1 : (1 : ℝ) ∈ S := ⟨zero_le_one, fun v hv hv0 ↦ by
    rw [orthogonalScaling_one]; exact hL v hv hv0⟩
  have hSclosed : IsClosed S := by
    have : S = Ici 0 ∩ ⋂ (v : E) (_ : v ∈ L ∧ v ≠ 0), {t : ℝ | 1 ≤ ‖U.orthogonalScaling t v‖} := by
      ext t
      simp only [S, mem_ofPred_eq, mem_inter_iff, mem_Ici, mem_iInter, and_imp]
    rw [this]
    exact isClosed_Ici.inter (isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (U.continuous_orthogonalScaling_apply v).norm)
  have hSlow (t : ℝ) (ht : t ∈ S) : t₀ < t := by
    by_contra hle
    push Not at hle
    have h1 := ht.2 w hwL hw0
    have h2 := U.norm_orthogonalScaling_mono ht.1 hle w
    linarith
  have hbdd : BddBelow S := ⟨0, fun t ht ↦ ht.1⟩
  set ts := sInf S
  have htsS : ts ∈ S := hSclosed.csInf_mem ⟨1, hS1⟩ hbdd
  have hts₀ : t₀ ≤ ts := le_csInf ⟨1, hS1⟩ fun t ht ↦ (hSlow t ht).le
  have hts1 : ts ≤ 1 := csInf_le hbdd hS1
  have htspos : 0 < ts := ht₀.trans_le hts₀
  refine ⟨ts, htspos, hts1, htsS.2, ?_⟩
  -- At the least admissible factor, a lattice vector outside `U` becomes a unit vector.
  by_contra hno
  push Not at hno
  have hgt (v : E) (hv : v ∈ L) (hvU : v ∉ U) : 1 < ‖U.orthogonalScaling ts v‖ :=
    lt_of_le_of_ne (htsS.2 v hv fun h ↦ hvU (h ▸ U.zero_mem)) (hno v hv hvU).symm
  set R := 2 / ts
  have hF := finite_setOf_norm_le hL R
  have hev1 : ∀ᶠ t in 𝓝 ts, ∀ v ∈ {v | v ∈ L ∧ ‖v‖ ≤ R}, v ∉ U →
      1 < ‖U.orthogonalScaling t v‖ := by
    refine (hF.eventually_all).2 fun v hv ↦ ?_
    by_cases hvU : v ∈ U
    · exact Eventually.of_forall fun _ h ↦ absurd hvU h
    · exact (continuousAt_const.eventually_lt
        (U.continuous_orthogonalScaling_apply v).norm.continuousAt (hgt v hv.1 hvU)).mono
        fun _ h _ ↦ h
  have hev2 : ∀ᶠ t in 𝓝 ts, ts / 2 < t := Ioi_mem_nhds (by linarith)
  obtain ⟨t, htlt, ht1, ht2⟩ := (hev1.and hev2).exists_lt
  have htS : t ∈ S := by
    refine ⟨by linarith, fun v hv hv0 ↦ ?_⟩
    by_cases hvU : v ∈ U
    · rw [U.orthogonalScaling_of_mem t hvU]
      exact hL v hv hv0
    by_cases hvR : ‖v‖ ≤ R
    · exact (ht1 v ⟨hv, hvR⟩ hvU).le
    · push Not at hvR
      have h1 := U.mul_norm_le_norm_orthogonalScaling (by linarith : 0 ≤ t) (by linarith) v
      have h2 : 1 ≤ t * ‖v‖ := by
        have h3 : ts / 2 * R = 1 := by
          simp only [R]
          field_simp
        have h4 := mul_lt_mul'' ht2 hvR (by positivity) (by positivity)
        linarith
      linarith
  exact absurd (csInf_le hbdd htS) (not_le.2 htlt)

/-! ### Normalization -/

/-- **Normalization of lattices.** Let `L` be a full-scale lattice spanning `E`, mapped into itself
by every element of a set `P` of linear isometries. Some linear automorphism `T` of `E` commuting
with every element of `P` sends `L` to a full-scale lattice containing a basis of `E` made of unit
vectors. -/
theorem exists_linearEquiv_normalized (P : Set (E ≃ₗᵢ[ℝ] E)) (hP : ∀ A ∈ P, ∀ v ∈ L, A v ∈ L)
    (hL : L.IsFullScale) (hspan : Submodule.span ℝ (L : Set E) = ⊤) :
    ∃ T : E ≃ₗ[ℝ] E, (∀ A ∈ P, ∀ x, T (A x) = A (T x)) ∧ (∀ v ∈ L, v ≠ 0 → 1 ≤ ‖T v‖) ∧
      ∃ u : Basis (Fin (finrank ℝ E)) ℝ E, ∀ i, (∃ v ∈ L, T v = u i) ∧ ‖u i‖ = 1 := by
  suffices h : ∀ k : ℕ, ∀ L : Submodule ℤ E, (∀ A ∈ P, ∀ v ∈ L, A v ∈ L) → L.IsFullScale →
      Submodule.span ℝ (L : Set E) = ⊤ → finrank ℝ E - finrank ℝ (unitSpan L) ≤ k →
      ∃ T : E ≃ₗ[ℝ] E, (∀ A ∈ P, ∀ x, T (A x) = A (T x)) ∧ (∀ v ∈ L, v ≠ 0 → 1 ≤ ‖T v‖) ∧
        ∃ u : Basis (Fin (finrank ℝ E)) ℝ E, ∀ i, (∃ v ∈ L, T v = u i) ∧ ‖u i‖ = 1 from
    h _ L hP hL hspan le_rfl
  -- When the unit vectors span `E`, there is nothing to do.
  have hbase (L : Submodule ℤ E) (hL : L.IsFullScale) (hU : unitSpan L = ⊤) :
      ∃ T : E ≃ₗ[ℝ] E, (∀ A ∈ P, ∀ x, T (A x) = A (T x)) ∧ (∀ v ∈ L, v ≠ 0 → 1 ≤ ‖T v‖) ∧
        ∃ u : Basis (Fin (finrank ℝ E)) ℝ E, ∀ i, (∃ v ∈ L, T v = u i) ∧ ‖u i‖ = 1 := by
    obtain ⟨u, hu⟩ := exists_basis_of_unitSpan_eq_top hU
    exact ⟨LinearEquiv.refl ℝ E, fun _ _ _ ↦ rfl, hL, u, fun i ↦ ⟨⟨u i, (hu i).1, rfl⟩, (hu i).2⟩⟩
  intro k
  induction k with
  | zero =>
    intro L _ hL _ hk
    refine hbase L hL (Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_))
    omega
  | succ k ih =>
    intro L hP hL hspan hk
    by_cases hU : unitSpan L = ⊤
    · exact hbase L hL hU
    obtain ⟨t, ht0, -, hfs, v, hvL, hvU, hv1⟩ := exists_orthogonalScaling hL hspan hU
    set U := unitSpan L
    set C := (U.orthogonalScalingEquiv ht0.ne')
    have hC (x : E) : C x = U.orthogonalScaling t x := rfl
    have hcomm (A : E ≃ₗᵢ[ℝ] E) (hA : A ∈ P) (x : E) : C (A x) = A (C x) := by
      rw [hC, hC, U.orthogonalScaling_map_comm A (map_unitSpan A (hP A hA))]
    set L' := L.map (C.toLinearMap.restrictScalars ℤ)
    have hmem' {x : E} : x ∈ L' ↔ ∃ y ∈ L, C y = x := Iff.rfl
    have hP' : ∀ A ∈ P, ∀ x ∈ L', A x ∈ L' := by
      rintro A hA _ ⟨y, hy, rfl⟩
      exact ⟨A y, hP A hA y hy, hcomm A hA y⟩
    have hL' : L'.IsFullScale := by
      rintro _ ⟨y, hy, rfl⟩ hy0
      exact hfs y hy fun h ↦ hy0 (by simp [h])
    have hspan' : Submodule.span ℝ (L' : Set E) = ⊤ := by
      have h : (L' : Set E) = C '' L := by
        ext x
        simp only [SetLike.mem_coe, hmem', mem_image]
      rw [h, show (⇑C : E → E) = ⇑(C : E →ₗ[ℝ] E) from rfl, Submodule.span_image, hspan,
        Submodule.map_top, LinearEquiv.range]
    have hlt : U < unitSpan L' := by
      refine IsConcreteLE.lt_iff_le_and_exists.2 ⟨Submodule.span_le.2 ?_, C v, ?_, ?_⟩
      · rintro u ⟨hu, hu1⟩
        have huU : u ∈ U := Submodule.subset_span ⟨hu, hu1⟩
        refine Submodule.subset_span ⟨⟨u, hu, ?_⟩, hu1⟩
        change C u = u
        rw [hC, U.orthogonalScaling_of_mem t huU]
      · exact Submodule.subset_span ⟨⟨v, hvL, rfl⟩, hv1⟩
      · rw [hC, U.orthogonalScaling_mem_iff ht0.ne']
        exact hvU
    have hk' : finrank ℝ E - finrank ℝ (unitSpan L') ≤ k := by
      have := Submodule.finrank_lt_finrank_of_lt hlt
      have := Submodule.finrank_le (unitSpan L')
      omega
    obtain ⟨T', hT'comm, hT'L, u, hu⟩ := ih L' hP' hL' hspan' hk'
    refine ⟨C.trans T', fun A hA x ↦ ?_, fun w hw hw0 ↦ ?_, u, fun i ↦ ?_⟩
    · rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hcomm A hA, hT'comm A hA]
    · exact hT'L (C w) ⟨w, hw, rfl⟩ fun h ↦ hw0 (C.injective (h.trans C.map_zero.symm))
    · obtain ⟨⟨_, ⟨y, hy, rfl⟩, hyu⟩, hu1⟩ := hu i
      exact ⟨⟨y, hy, hyu⟩, hu1⟩

end Submodule.IsFullScale

namespace Submodule

/-- **Normalization of discrete lattices.** Let `L` be a discrete `ℤ`-submodule spanning `E`, mapped
into itself by every element of a set `P` of linear isometries. Some linear automorphism `T` of `E`
commuting with every element of `P` sends `L` to a full-scale lattice containing a basis of `E` made
of unit vectors. -/
theorem exists_linearEquiv_normalized_of_discreteTopology {L : Submodule ℤ E} [DiscreteTopology L]
    (P : Set (E ≃ₗᵢ[ℝ] E)) (hP : ∀ A ∈ P, ∀ v ∈ L, A v ∈ L)
    (hspan : Submodule.span ℝ (L : Set E) = ⊤) :
    ∃ T : E ≃ₗ[ℝ] E, (∀ A ∈ P, ∀ x, T (A x) = A (T x)) ∧ (∀ v ∈ L, v ≠ 0 → 1 ≤ ‖T v‖) ∧
      ∃ u : Basis (Fin (finrank ℝ E)) ℝ E, ∀ i, (∃ v ∈ L, T v = u i) ∧ ‖u i‖ = 1 := by
  -- The nonzero vectors of `L` have norm at least some `ε > 0`.
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_discrete ({0} : Set L)) 0 rfl
  have hεL (v : E) (hv : v ∈ L) (hv0 : v ≠ 0) : ε ≤ ‖v‖ := by
    by_contra hlt
    push Not at hlt
    have h := hball (mem_ball_zero_iff.2 (show ‖(⟨v, hv⟩ : L)‖ < ε from hlt))
    exact hv0 (congrArg Subtype.val h)
  -- Rescale `L` by `ε⁻¹`, then normalize.
  set D := LinearEquiv.smulOfNeZero ℝ E ε⁻¹ (inv_ne_zero hε.ne')
  have hD (x : E) : D x = ε⁻¹ • x := rfl
  set L₁ := L.map (D.toLinearMap.restrictScalars ℤ)
  have hP₁ : ∀ A ∈ P, ∀ x ∈ L₁, A x ∈ L₁ := by
    rintro A hA _ ⟨y, hy, rfl⟩
    exact ⟨A y, hP A hA y hy, by
      change D (A y) = A (D y)
      rw [hD, hD, map_smul]⟩
  have hL₁ : L₁.IsFullScale := by
    rintro _ ⟨y, hy, rfl⟩ hy0
    change 1 ≤ ‖D y‖
    have hy0' : y ≠ 0 := fun h ↦ hy0 (by simp [h])
    rw [hD, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε, inv_mul_eq_div,
      le_div_iff₀ hε, one_mul]
    exact hεL y hy hy0'
  have hspan₁ : Submodule.span ℝ (L₁ : Set E) = ⊤ := by
    have h : (L₁ : Set E) = D '' L := by
      ext x
      simp only [SetLike.mem_coe, mem_image]
      exact Iff.rfl
    rw [h, show (⇑D : E → E) = ⇑(D : E →ₗ[ℝ] E) from rfl, Submodule.span_image, hspan,
      Submodule.map_top, LinearEquiv.range]
  obtain ⟨T, hTcomm, hTL, u, hu⟩ := IsFullScale.exists_linearEquiv_normalized P hP₁ hL₁ hspan₁
  refine ⟨D.trans T, fun A hA x ↦ ?_, fun w hw hw0 ↦ ?_, u, fun i ↦ ?_⟩
  · rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
      show D (A x) = A (D x) by rw [hD, hD, map_smul], hTcomm A hA]
  · exact hTL (D w) ⟨w, hw, rfl⟩ fun h ↦ hw0 (D.injective (h.trans D.map_zero.symm))
  · obtain ⟨⟨_, ⟨y, hy, rfl⟩, hyu⟩, hu1⟩ := hu i
    exact ⟨⟨y, hy, hyu⟩, hu1⟩

end Submodule

/-! ### Normalized crystallographic groups -/

namespace AffineIsometryEquiv

variable {Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)}

/-- The affine isometry with the linear part of `f` and translation part `T (f 0)`. For a linear
automorphism `T` commuting with the linear part of `f`, it is `T ∘ f ∘ T⁻¹`
(`AffineIsometryEquiv.conjLinear_apply_apply`). -/
def conjLinear (T : E ≃ₗ[ℝ] E) (f : E ≃ᵃⁱ[ℝ] E) : E ≃ᵃⁱ[ℝ] E :=
  f.linearIsometryEquiv.toAffineIsometryEquiv.trans (constVAdd ℝ E (T (f 0)))

omit [FiniteDimensional ℝ E] in
theorem conjLinear_apply (T : E ≃ₗ[ℝ] E) (f : E ≃ᵃⁱ[ℝ] E) (x : E) :
    conjLinear T f x = T (f 0) + f.linearIsometryEquiv x :=
  rfl

omit [FiniteDimensional ℝ E] in
theorem linearIsometryEquiv_conjLinear (T : E ≃ₗ[ℝ] E) (f : E ≃ᵃⁱ[ℝ] E) :
    (conjLinear T f).linearIsometryEquiv = f.linearIsometryEquiv := by
  ext x
  have h := apply_eq_add (conjLinear T f) x
  rw [conjLinear_apply, conjLinear_apply, f.linearIsometryEquiv.map_zero, add_zero] at h
  exact (add_left_cancel h).symm

omit [FiniteDimensional ℝ E] in
/-- `conjLinear T` sends the translation by `v` to the translation by `T v`. -/
theorem conjLinear_constVAdd (T : E ≃ₗ[ℝ] E) (v : E) :
    conjLinear T (constVAdd ℝ E v) = constVAdd ℝ E (T v) := by
  ext x
  simp [conjLinear_apply]

omit [FiniteDimensional ℝ E] in
/-- If `T` commutes with the linear part of `f`, then `conjLinear T f ∘ T = T ∘ f`. -/
theorem conjLinear_apply_apply (T : E ≃ₗ[ℝ] E) (f : E ≃ᵃⁱ[ℝ] E)
    (hT : ∀ x, T (f.linearIsometryEquiv x) = f.linearIsometryEquiv (T x)) (y : E) :
    conjLinear T f (T y) = T (f y) := by
  rw [conjLinear_apply, ← hT, apply_eq_add f y, map_add]

/-- Conjugation by a linear automorphism `T` commuting with the point group of `Γ`, as a
homomorphism from `Γ`: it sends `f` to `conjLinear T f`, which is `T ∘ f ∘ T⁻¹`
(`AffineIsometryEquiv.conjLinear_apply_apply`). -/
def conjLinearHom (T : E ≃ₗ[ℝ] E)
    (hT : ∀ A ∈ pointGroup Γ, ∀ x, T (A x) = A (T x)) : Γ →* E ≃ᵃⁱ[ℝ] E :=
  MonoidHom.mk' (fun f ↦ conjLinear T f) fun f g ↦ by
    have hf : ∀ x, T ((f : E ≃ᵃⁱ[ℝ] E).linearIsometryEquiv x) =
        (f : E ≃ᵃⁱ[ℝ] E).linearIsometryEquiv (T x) := hT _ ⟨f, f.2, rfl⟩
    ext x
    simp only [conjLinear_apply, Subgroup.coe_mul, coe_mul, Function.comp_apply]
    rw [apply_eq_add (f : E ≃ᵃⁱ[ℝ] E) ((g : E ≃ᵃⁱ[ℝ] E) 0), map_add, hf]
    rw [map_add]
    have h : ((f : E ≃ᵃⁱ[ℝ] E) * g).linearIsometryEquiv =
        (f : E ≃ᵃⁱ[ℝ] E).linearIsometryEquiv * (g : E ≃ᵃⁱ[ℝ] E).linearIsometryEquiv :=
      map_mul (linearIsometryEquivHom E) _ _
    rw [h]
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply]
    abel

omit [FiniteDimensional ℝ E] in
theorem conjLinearHom_injective (T : E ≃ₗ[ℝ] E)
    (hT : ∀ A ∈ pointGroup Γ, ∀ x, T (A x) = A (T x)) :
    Function.Injective (conjLinearHom (Γ := Γ) T hT) := by
  intro f g h
  have h' : conjLinear T f = conjLinear T g := h
  have hlin := congrArg (fun k : E ≃ᵃⁱ[ℝ] E ↦ k.linearIsometryEquiv) h'
  rw [linearIsometryEquiv_conjLinear, linearIsometryEquiv_conjLinear] at hlin
  have h0 : T ((f : E ≃ᵃⁱ[ℝ] E) 0) = T ((g : E ≃ᵃⁱ[ℝ] E) 0) := by
    have := congrArg (fun k : E ≃ᵃⁱ[ℝ] E ↦ k 0) h'
    simpa [conjLinear_apply] using this
  apply Subtype.ext
  ext x
  rw [apply_eq_add (f : E ≃ᵃⁱ[ℝ] E), apply_eq_add (g : E ≃ᵃⁱ[ℝ] E), T.injective h0, hlin]

/-- **Normalization of crystallographic groups.** Every crystallographic group of affine
isometries of `E` is isomorphic to a crystallographic group whose translation lattice is
full-scale and contains a basis of `E` made of unit vectors. -/
theorem IsCrystallographic.exists_normalized (hΓ : IsCrystallographic Γ) :
    ∃ Γ' : Subgroup (E ≃ᵃⁱ[ℝ] E), IsCrystallographic Γ' ∧ Nonempty (Γ ≃* Γ') ∧
      (translationLattice Γ').IsFullScale ∧
      ∃ u : Basis (Fin (finrank ℝ E)) ℝ E, ∀ i, u i ∈ translationLattice Γ' ∧ ‖u i‖ = 1 := by
  classical
  have := hΓ.discreteTopology
  have hP : ∀ A ∈ (pointGroup Γ : Set (E ≃ₗᵢ[ℝ] E)), ∀ v ∈ translationLattice Γ,
      A v ∈ translationLattice Γ := by
    rintro _ ⟨f, hf, rfl⟩ v hv
    change f.linearIsometryEquiv v ∈ translationLattice Γ
    rw [mem_translationLattice, ← mul_constVAdd_mul_inv]
    exact Γ.mul_mem (Γ.mul_mem hf hv) (Γ.inv_mem hf)
  obtain ⟨T, hT, hTL, u, hu⟩ :=
    Submodule.exists_linearEquiv_normalized_of_discreteTopology
      (pointGroup Γ : Set (E ≃ₗᵢ[ℝ] E)) hP hΓ.span_translationLattice
  set φ := conjLinearHom (Γ := Γ) T hT
  have hφ := conjLinearHom_injective (Γ := Γ) T hT
  set Γ' := φ.range
  -- The translation lattice of `Γ'` is the image of that of `Γ` under `T`.
  have hlat (v : E) : v ∈ translationLattice Γ' ↔ ∃ w ∈ translationLattice Γ, T w = v := by
    rw [mem_translationLattice]
    constructor
    · rintro ⟨f, hf⟩
      have hf' : conjLinear T f = constVAdd ℝ E v := hf
      have hlin := congrArg (fun k : E ≃ᵃⁱ[ℝ] E ↦ k.linearIsometryEquiv) hf'
      rw [linearIsometryEquiv_conjLinear, linearIsometryEquiv_constVAdd] at hlin
      have hf0 := (linearIsometryEquiv_eq_refl_iff _).1 hlin
      refine ⟨(f : E ≃ᵃⁱ[ℝ] E) 0, ?_, ?_⟩
      · rw [mem_translationLattice, ← hf0]
        exact f.2
      · have := congrArg (fun k : E ≃ᵃⁱ[ℝ] E ↦ k 0) hf'
        simpa [conjLinear_apply] using this
    · rintro ⟨w, hw, rfl⟩
      refine ⟨⟨constVAdd ℝ E w, hw⟩, ?_⟩
      exact conjLinear_constVAdd T w
  have hspan' : Submodule.span ℝ (translationLattice Γ' : Set E) = ⊤ := by
    have h : (translationLattice Γ' : Set E) = T '' (translationLattice Γ : Set E) := by
      ext v
      simp only [SetLike.mem_coe, hlat, mem_image]
    rw [h, show (⇑T : E → E) = ⇑(T : E →ₗ[ℝ] E) from rfl, Submodule.span_image,
      hΓ.span_translationLattice, Submodule.map_top, LinearEquiv.range]
  -- `Γ'` is discrete: `T` distorts distances by a bounded factor.
  have hdisc : DiscreteTopology Γ' := by
    rw [discreteTopology_iff_finite_dist_le]
    intro x r
    set S := (T.symm : E →ₗ[ℝ] E).toContinuousLinearMap
    have hfin := (discreteTopology_iff_finite_dist_le Γ).1 inferInstance (T.symm x) (‖S‖ * r)
    refine ((hfin.image (conjLinear T)).subset ?_)
    rintro _ ⟨⟨f, rfl⟩, hr⟩
    refine ⟨f, ⟨f.2, ?_⟩, rfl⟩
    have h1 : conjLinear T f x = T ((f : E ≃ᵃⁱ[ℝ] E) (T.symm x)) := by
      conv_lhs => rw [← T.apply_symm_apply x]
      exact conjLinear_apply_apply T f (hT _ ⟨f, f.2, rfl⟩) _
    have h2 : (f : E ≃ᵃⁱ[ℝ] E) (T.symm x) - T.symm x = T.symm (conjLinear T f x - x) := by
      rw [h1, map_sub, T.symm_apply_apply]
    change dist (conjLinear T f x) x ≤ r at hr
    rw [dist_eq_norm, h2]
    calc ‖T.symm (conjLinear T f x - x)‖ = ‖S (conjLinear T f x - x)‖ := rfl
      _ ≤ ‖S‖ * ‖conjLinear T f x - x‖ := S.le_opNorm _
      _ ≤ ‖S‖ * r := by
          gcongr
          rwa [← dist_eq_norm]
  refine ⟨Γ', isCrystallographic_of_span_eq_top hspan', ⟨MonoidHom.ofInjective hφ⟩,
    fun v hv hv0 ↦ ?_, u, fun i ↦ ⟨(hlat _).2 (hu i).1, (hu i).2⟩⟩
  obtain ⟨w, hw, rfl⟩ := (hlat v).1 hv
  exact hTL w hw fun h ↦ hv0 (by rw [h, map_zero])

end AffineIsometryEquiv
