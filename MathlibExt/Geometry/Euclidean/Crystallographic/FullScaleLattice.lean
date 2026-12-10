/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Full-scale lattices

A `ℤ`-submodule `L` of a finite-dimensional real inner product space `E` is full-scale if all its
nonzero vectors have norm at least `1` (`Submodule.IsFullScale`). This file proves bounds, depending
only on the dimension `n` of `E`, for full-scale lattices containing unit vectors:

* `Finset.card_le_of_one_le_dist`: a finite set of points of norm at most `R` that are pairwise at
  distance at least `1` has at most `InnerProductSpace.packingBound n R` elements. The proof sorts
  the points by the integer parts of their coordinates in an orthonormal basis, scaled by `n + 1`.
* `Submodule.exists_mem_span_int_norm_sub_le`: every vector of the real span of `m` vectors of norm
  at most `1` is within distance `m / 2` of their integer span.
* `Submodule.IsFullScale.inv_lt_norm_sub_starProjection`: a lattice vector outside the span `W` of
  `m` lattice vectors of norm at most `1` has a component orthogonal to `W` of norm more than
  `1 / packingBound n (m / 2 + 1)`.
* `Submodule.IsFullScale.factorial_smul_mem_span`: if `u` is a basis of `E` made of lattice vectors
  of norm at most `1`, then `d • v` lies in the integer span of `u` for every lattice vector `v`,
  where `d` only depends on `n`.
* `Submodule.IsFullScale.abs_repr_le`: the coordinates of a vector `x` in such a basis are bounded
  by a multiple of `‖x‖` that only depends on `n`.
* `Submodule.IsFullScale.exists_int_eq_mul_repr`: hence a linear map preserving the lattice and the
  norms of the basis vectors has a matrix in this basis whose entries, multiplied by `d`, are
  integers bounded in terms of `n` only.

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, Graduate Texts in Mathematics 149,
  3rd ed., Springer, 2019, Chapter 7, §7.5 (full-scale lattices).
* Adapted from Lean code by co-author Tsutomu Okano (toskua), his original work, which is not
  publicly available.
-/

@[expose] public section

open Module Set

open scoped RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A `ℤ`-submodule of a real normed additive group is full-scale if all its nonzero vectors have
norm at least `1`. -/
def Submodule.IsFullScale (L : Submodule ℤ E) : Prop :=
  ∀ v ∈ L, v ≠ 0 → 1 ≤ ‖v‖

/-- The bound `(2 ⌈(n + 1) R⌉₊ + 2) ^ n` on the size of a finite set of points of norm at most `R`
that are pairwise at distance at least `1` in a real inner product space of dimension `n`. -/
def InnerProductSpace.packingBound (n : ℕ) (R : ℝ) : ℕ :=
  (2 * ⌈((n : ℝ) + 1) * R⌉₊ + 2) ^ n

/-- `packingBound n R` is monotone in the radius `R`. -/
theorem InnerProductSpace.packingBound_mono (n : ℕ) {R R' : ℝ} (h : R ≤ R') :
    packingBound n R ≤ packingBound n R' := by
  unfold packingBound
  gcongr

/-- `packingBound n R` is positive. -/
theorem InnerProductSpace.packingBound_pos (n : ℕ) (R : ℝ) : 0 < packingBound n R :=
  pow_pos (by omega) n

open InnerProductSpace (packingBound packingBound_mono packingBound_pos)

/-! ### Packing -/

/-- In a real inner product space of dimension `n`, a finite set of points of norm at most `R`,
pairwise at distance at least `1`, has at most `(2 ⌈(n + 1) R⌉₊ + 2) ^ n` elements. -/
theorem Finset.card_le_of_one_le_dist (s : Finset E) {R : ℝ} (hR : ∀ x ∈ s, ‖x‖ ≤ R)
    (hs : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1 ≤ dist x y) :
    s.card ≤ packingBound (finrank ℝ E) R := by
  classical
  set n := finrank ℝ E
  set e := stdOrthonormalBasis ℝ E
  set M := ⌈((n : ℝ) + 1) * R⌉₊
  let f : E → Fin n → ℤ := fun x i ↦ ⌊((n : ℝ) + 1) * ⟪e i, x⟫⌋
  let t : Finset (Fin n → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (-(M : ℤ) - 1) M
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hcard : t.card = packingBound n R := by
    simp only [t, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, packingBound]
    congr 1
    omega
  rw [← hcard]
  refine Finset.card_le_card_of_injOn f (fun x hx ↦ ?_) fun x hx y hy hxy ↦ ?_
  · -- The scaled coordinates of `x` lie in `[-M, M]`.
    simp only [t, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have h1 : |⟪e i, x⟫| ≤ R := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [e.orthonormal.1 i, one_mul]
      exact hR x hx
    have h2 : ((n : ℝ) + 1) * R ≤ M := Nat.le_ceil _
    have h3 := abs_le.1 h1
    constructor
    · refine Int.le_floor.2 ?_
      push_cast
      nlinarith
    · refine Int.floor_le_iff.2 ?_
      push_cast
      nlinarith
  · -- Points with the same integer parts are at distance less than `1`.
    by_contra hne
    have hd := hs x hx y hy hne
    have hcoord (i : Fin n) : |⟪e i, x - y⟫| ≤ 1 / ((n : ℝ) + 1) := by
      have h := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun hxy i)
      rw [← mul_sub, ← inner_sub_right, abs_mul, abs_of_pos hn] at h
      rw [le_div_iff₀ hn, mul_comm]
      exact h.le
    have hsq : ‖x - y‖ ^ 2 ≤ n / ((n : ℝ) + 1) ^ 2 := by
      have h := e.sum_inner_mul_inner (x - y) (x - y)
      rw [real_inner_self_eq_norm_sq] at h
      rw [← h]
      calc ∑ i, ⟪x - y, e i⟫ * ⟪e i, x - y⟫ ≤ ∑ _i : Fin n, (1 / ((n : ℝ) + 1)) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [real_inner_comm, ← sq, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
        _ = n / ((n : ℝ) + 1) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp
    have hlt : (n : ℝ) / ((n : ℝ) + 1) ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith
    rw [dist_eq_norm] at hd
    nlinarith [norm_nonneg (x - y)]

omit [FiniteDimensional ℝ E] in
/-- Every vector of the real span of a finite family of vectors of norm at most `1` is within
distance half the size of the family of their integer span. -/
theorem Submodule.exists_mem_span_int_norm_sub_le {J : Type*} [Fintype J] (w : J → E)
    (hw : ∀ j, ‖w j‖ ≤ 1) {y : E} (hy : y ∈ Submodule.span ℝ (range w)) :
    ∃ z ∈ Submodule.span ℤ (range w), ‖y - z‖ ≤ Fintype.card J / 2 := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hy
  refine ⟨∑ j, round (c j) • w j, Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩), ?_⟩
  have h : ∑ j, c j • w j - ∑ j, round (c j) • w j = ∑ j, (c j - round (c j)) • w j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sub_smul, Int.cast_smul_eq_zsmul]
  rw [h]
  calc ‖∑ j, (c j - round (c j)) • w j‖ ≤ ∑ j, ‖(c j - round (c j)) • w j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : J, (1 / 2 : ℝ) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
        calc |c j - round (c j)| * ‖w j‖ ≤ 1 / 2 * 1 :=
              mul_le_mul (abs_sub_round _) (hw j) (norm_nonneg _) (by norm_num)
          _ = 1 / 2 := mul_one _
    _ = Fintype.card J / 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

namespace Submodule.IsFullScale

variable {L : Submodule ℤ E}

/-- A full-scale lattice has at most `packingBound n R` vectors of norm at most `R`, where
`n = finrank ℝ E` is the dimension of `E`, in the form of a bound on injective families. -/
theorem card_le_packingBound (hL : L.IsFullScale) {m : ℕ} (f : Fin m → E)
    (hf : Function.Injective f) (hfL : ∀ k, f k ∈ L) {R : ℝ} (hR : ∀ k, ‖f k‖ ≤ R) :
    m ≤ packingBound (finrank ℝ E) R := by
  classical
  have h := (Finset.univ.image f).card_le_of_one_le_dist (R := R)
    (by simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff]; exact hR)
    (by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
        forall_apply_eq_imp_iff]
      intro k l hkl
      rw [dist_eq_norm]
      exact hL _ (L.sub_mem (hfL k) (hfL l)) (sub_ne_zero.2 hkl))
  rwa [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin] at h

/-- A vector `v` of a full-scale lattice `L` outside the span `W` of a finite family of vectors of
`L` of norm at most `1` has a component orthogonal to `W` of norm more than
`1 / packingBound n (m / 2 + 1)`, where `m` is the size of the family and `n = finrank ℝ E` is the
dimension of `E`. Otherwise the vectors `k • v`, reduced modulo the integer span
of the family, would give too many short lattice vectors. -/
theorem inv_lt_norm_sub_starProjection (hL : L.IsFullScale) {J : Type*} [Fintype J] (w : J → E)
    (hwL : ∀ j, w j ∈ L) (hw : ∀ j, ‖w j‖ ≤ 1) {v : E} (hvL : v ∈ L)
    (hvW : v ∉ Submodule.span ℝ (range w)) :
    ((packingBound (finrank ℝ E) (Fintype.card J / 2 + 1) : ℕ) : ℝ)⁻¹ <
      ‖v - (Submodule.span ℝ (range w)).starProjection v‖ := by
  classical
  set W := Submodule.span ℝ (range w)
  set B := packingBound (finrank ℝ E) (Fintype.card J / 2 + 1)
  set δ := ‖v - W.starProjection v‖
  have hδ : 0 < δ := norm_pos_iff.2 fun h ↦ hvW (Submodule.starProjection_eq_self_iff.1
    (sub_eq_zero.1 h).symm)
  have hspan : Submodule.span ℤ (range w) ≤ L := Submodule.span_le.2 (range_subset_iff.2 hwL)
  by_contra hle
  push Not at hle
  -- Reduce the multiples of `v` modulo the integer span of `w`.
  have hred (k : Fin (B + 1)) : ∃ z ∈ Submodule.span ℤ (range w),
      ‖W.starProjection ((k : ℕ) • v) - z‖ ≤ Fintype.card J / 2 :=
    Submodule.exists_mem_span_int_norm_sub_le w hw (by
      rw [Submodule.starProjection_apply]
      exact (W.orthogonalProjectionOnto _).2)
  choose z hz hzle using hred
  let p : Fin (B + 1) → E := fun k ↦ (k : ℕ) • v - z k
  have hpL (k : Fin (B + 1)) : p k ∈ L := L.sub_mem (nsmul_mem hvL _) (hspan (hz k))
  have hperp (k : Fin (B + 1)) :
      ‖(k : ℕ) • v - W.starProjection ((k : ℕ) • v)‖ = ((k : ℕ) : ℝ) * δ := by
    rw [map_nsmul, ← nsmul_sub, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]
  have hp (k : Fin (B + 1)) : ‖p k‖ ≤ Fintype.card J / 2 + 1 := by
    have h1 : p k = ((k : ℕ) • v - W.starProjection ((k : ℕ) • v)) +
        (W.starProjection ((k : ℕ) • v) - z k) := by
      simp only [p, sub_add_sub_cancel]
    have h2 : ((k : ℕ) : ℝ) * δ ≤ 1 := by
      calc ((k : ℕ) : ℝ) * δ ≤ B * δ := by
            gcongr
            exact_mod_cast Nat.lt_succ_iff.1 k.2
        _ ≤ B * (B : ℝ)⁻¹ := by gcongr
        _ ≤ 1 := by
            rcases Nat.eq_zero_or_pos B with hB | hB
            · simp [hB]
            · rw [mul_inv_cancel₀ (by exact_mod_cast hB.ne')]
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [hperp]
    linarith [hzle k]
  have hinj : Function.Injective p := by
    intro k l hkl
    by_contra hne
    have hkl' : ((k : ℕ) : ℝ) - (l : ℕ) ≠ 0 := by
      rw [sub_ne_zero]
      exact fun h ↦ hne (Fin.ext (by exact_mod_cast h))
    have hW : Submodule.span ℤ (range w) ≤ W.restrictScalars ℤ :=
      Submodule.span_le.2 fun _ hx ↦ Submodule.subset_span hx
    have hmem : (((k : ℕ) : ℝ) - (l : ℕ)) • v ∈ W := by
      have h : (((k : ℕ) : ℝ) - (l : ℕ)) • v = z k - z l := by
        simp only [p] at hkl
        rw [sub_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
        rw [sub_eq_sub_iff_sub_eq_sub] at hkl
        rw [hkl]
      rw [h]
      exact W.sub_mem (hW (hz k)) (hW (hz l))
    apply hvW
    have h := W.smul_mem (((k : ℕ) : ℝ) - (l : ℕ))⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ hkl', one_smul] at h
  have := hL.card_le_packingBound p hinj hpL hp
  omega

/-- If `u` is a basis of `E` made of vectors of norm at most `1` of a full-scale lattice `L`, then
for every `v ∈ L` some multiple `m • v` with `0 < m ≤ packingBound n (n / 2)` lies in the integer
span of `u`, where `n = finrank ℝ E` is the dimension of `E`. -/
theorem exists_pos_le_smul_mem_span (hL : L.IsFullScale) {ι : Type*} [Finite ι]
    (u : Basis ι ℝ E) (huL : ∀ i, u i ∈ L) (hu : ∀ i, ‖u i‖ ≤ 1) {v : E} (hvL : v ∈ L) :
    ∃ m : ℕ, 0 < m ∧ m ≤ packingBound (finrank ℝ E) (finrank ℝ E / 2) ∧
      m • v ∈ Submodule.span ℤ (range u) := by
  classical
  have := Fintype.ofFinite ι
  set B := packingBound (finrank ℝ E) (finrank ℝ E / 2)
  have hspan : Submodule.span ℤ (range u) ≤ L := Submodule.span_le.2 (range_subset_iff.2 huL)
  have hcard : (Fintype.card ι : ℝ) = finrank ℝ E := by
    rw [finrank_eq_card_basis u]
  have hred (k : Fin (B + 1)) : ∃ z ∈ Submodule.span ℤ (range u),
      ‖(k : ℕ) • v - z‖ ≤ Fintype.card ι / 2 :=
    Submodule.exists_mem_span_int_norm_sub_le u hu (by rw [u.span_eq]; trivial)
  choose z hz hzle using hred
  let p : Fin (B + 1) → E := fun k ↦ (k : ℕ) • v - z k
  have hpL (k : Fin (B + 1)) : p k ∈ L := L.sub_mem (nsmul_mem hvL _) (hspan (hz k))
  have hp (k : Fin (B + 1)) : ‖p k‖ ≤ finrank ℝ E / 2 := by
    rw [← hcard]
    exact hzle k
  have hni : ¬ Function.Injective p := fun hinj ↦ by
    have := hL.card_le_packingBound p hinj hpL hp
    omega
  simp only [Function.Injective, not_forall] at hni
  obtain ⟨k, l, hkl, hne⟩ := hni
  -- Order the two indices.
  wlog hlt : (l : ℕ) < k generalizing k l
  · have hlt' : (k : ℕ) < l := lt_of_le_of_ne (not_lt.1 hlt)
      fun h ↦ hne (Fin.ext h)
    exact this l k hkl.symm (Ne.symm hne) hlt'
  refine ⟨k - l, Nat.sub_pos_of_lt hlt, (Nat.sub_le _ _).trans (Nat.lt_succ_iff.1 k.2), ?_⟩
  have h : ((k : ℕ) - l) • v = z k - z l := by
    have h1 : (k : ℕ) • v = ((k : ℕ) - l) • v + (l : ℕ) • v := by
      rw [← add_nsmul, Nat.sub_add_cancel hlt.le]
    simp only [p] at hkl
    rw [sub_eq_sub_iff_sub_eq_sub, h1, add_sub_cancel_right] at hkl
    exact hkl
  rw [h]
  exact Submodule.sub_mem _ (hz k) (hz l)

/-- If `u` is a basis of `E` made of vectors of norm at most `1` of a full-scale lattice `L`, then
`d • v` lies in the integer span of `u` for every `v ∈ L`, where `d = (packingBound n (n / 2))!`
and `n = finrank ℝ E` is the dimension of `E`. -/
theorem factorial_smul_mem_span (hL : L.IsFullScale) {ι : Type*} [Finite ι] (u : Basis ι ℝ E)
    (huL : ∀ i, u i ∈ L) (hu : ∀ i, ‖u i‖ ≤ 1) {v : E} (hvL : v ∈ L) :
    (packingBound (finrank ℝ E) (finrank ℝ E / 2)).factorial • v ∈
      Submodule.span ℤ (range u) := by
  obtain ⟨m, hm, hmB, hmv⟩ := hL.exists_pos_le_smul_mem_span u huL hu hvL
  obtain ⟨c, hc⟩ := Nat.dvd_factorial hm hmB
  rw [hc, mul_nsmul]
  exact nsmul_mem hmv _

/-- The coordinates of a vector `x` in a basis of `E` made of vectors of norm at most `1` of a
full-scale lattice are at most `packingBound n (n / 2 + 1) * ‖x‖` in absolute value, where
`n = finrank ℝ E` is the dimension of `E`. -/
theorem abs_repr_le (hL : L.IsFullScale) {ι : Type*} [Finite ι]
    (u : Basis ι ℝ E) (huL : ∀ i, u i ∈ L) (hu : ∀ i, ‖u i‖ ≤ 1) (x : E) (i : ι) :
    |u.repr x i| ≤ packingBound (finrank ℝ E) (finrank ℝ E / 2 + 1) * ‖x‖ := by
  classical
  have := Fintype.ofFinite ι
  set J := {j : ι // j ≠ i}
  let w : J → E := fun j ↦ u j
  set W := Submodule.span ℝ (range w)
  have hui : u i ∉ W := by
    intro h
    have h' := Submodule.span_mono (R := ℝ) (s := range w) (t := u '' {j | j ≠ i})
      (by rintro _ ⟨j, rfl⟩; exact ⟨j, j.2, rfl⟩) h
    exact u.linearIndependent.notMem_span_image (s := {j | j ≠ i}) (by simp) h'
  have hδ := hL.inv_lt_norm_sub_starProjection w (fun j ↦ huL j) (fun j ↦ hu j) (huL i) hui
  have hJ : (Fintype.card J : ℝ) / 2 + 1 ≤ finrank ℝ E / 2 + 1 := by
    rw [finrank_eq_card_basis u]
    gcongr
    exact_mod_cast Fintype.card_subtype_le _
  have hB := packingBound_mono (finrank ℝ E) hJ
  -- The orthogonal residual of `x` is its `i`-th coordinate times that of `u i`.
  have hres : x - W.starProjection x = u.repr x i • (u i - W.starProjection (u i)) := by
    conv_lhs => rw [← u.sum_repr x]
    rw [map_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · rw [map_smul, smul_sub]
    · intro j _ hj
      have hmem : u j ∈ W := Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
      rw [map_smul, Submodule.starProjection_eq_self_iff.2 hmem, sub_self]
    · simp
  have hnorm : |u.repr x i| * ‖u i - W.starProjection (u i)‖ ≤ ‖x‖ := by
    have h := Wᗮ.norm_starProjection_apply_le x
    rw [W.starProjection_orthogonal] at h
    change ‖x - W.starProjection x‖ ≤ ‖x‖ at h
    rwa [hres, norm_smul, Real.norm_eq_abs] at h
  set δ := ‖u i - W.starProjection (u i)‖
  set C := (packingBound (finrank ℝ E) (finrank ℝ E / 2 + 1) : ℝ)
  have hC : (packingBound (finrank ℝ E) (Fintype.card J / 2 + 1) : ℝ) ≤ C := Nat.cast_le.2 hB
  have hpos : (0 : ℝ) < packingBound (finrank ℝ E) (Fintype.card J / 2 + 1) :=
    Nat.cast_pos.2 (packingBound_pos _ _)
  have h1 : 1 < C * δ :=
    ((inv_lt_iff_one_lt_mul₀' hpos).1 hδ).trans_le
      (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
  calc |u.repr x i| = |u.repr x i| * 1 := (mul_one _).symm
    _ ≤ |u.repr x i| * (C * δ) := by gcongr
    _ = C * (|u.repr x i| * δ) := by ring
    _ ≤ C * ‖x‖ := by gcongr

/-- If `u` is a basis of `E` made of vectors of norm at most `1` of a full-scale lattice `L`, and
`A` is a linear map sending `L` into itself and each `u j` to a vector of norm at most `1`, then the
entries of the matrix of `A` in the basis `u`, multiplied by `d = (packingBound n (n / 2))!`, are
integers of absolute value at most `d * packingBound n (n / 2 + 1)`, where `n = finrank ℝ E` is the
dimension of `E`. -/
theorem exists_int_eq_mul_repr (hL : L.IsFullScale) {ι : Type*} [Finite ι]
    (u : Basis ι ℝ E) (huL : ∀ i, u i ∈ L) (hu : ∀ i, ‖u i‖ ≤ 1) (A : E →ₗ[ℝ] E)
    (hAL : ∀ v ∈ L, A v ∈ L) (hA : ∀ j, ‖A (u j)‖ ≤ 1) (i j : ι) :
    ∃ m : ℤ, (m : ℝ) = (packingBound (finrank ℝ E) (finrank ℝ E / 2)).factorial *
        u.repr (A (u j)) i ∧
      |m| ≤ (packingBound (finrank ℝ E) (finrank ℝ E / 2)).factorial *
        packingBound (finrank ℝ E) (finrank ℝ E / 2 + 1) := by
  have := Fintype.ofFinite ι
  set d := (packingBound (finrank ℝ E) (finrank ℝ E / 2)).factorial
  have hmem := hL.factorial_smul_mem_span u huL hu (hAL _ (huL j))
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hmem
  have hrepr : u.repr (d • A (u j)) i = c i := by
    rw [← hc]
    have h : ∑ k, c k • u k = ∑ k, (c k : ℝ) • u k :=
      Finset.sum_congr rfl fun k _ ↦ (Int.cast_smul_eq_zsmul ℝ _ _).symm
    rw [h, u.repr_sum_self]
  refine ⟨c i, ?_, ?_⟩
  · rw [← hrepr, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul]
  · have hb := hL.abs_repr_le u huL hu (A (u j)) i
    have h1 : |(c i : ℝ)| ≤ d * packingBound (finrank ℝ E) (finrank ℝ E / 2 + 1) := by
      rw [← hrepr, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul, abs_mul, Nat.abs_cast]
      gcongr
      calc |u.repr (A (u j)) i| ≤ _ * ‖A (u j)‖ := hb
        _ ≤ _ * 1 := by gcongr; exact hA j
        _ = _ := mul_one _
    exact_mod_cast h1

end Submodule.IsFullScale
