/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Lorentzian.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Topology.Instances.Matrix

/-!
# Quadratic forms with Lorentzian signature

Linear algebra behind Brändén and Huh, *Lorentzian polynomials*, Lemma 2.5: the reverse
Cauchy–Schwarz description of symmetric matrices with at most one positive eigenvalue, and of
nonsingular ones with exactly one; the propagation of the Lorentzian signature along a connected
family of nonsingular matrices; and the descriptions of strictly Lorentzian and of stable quadratic
forms with nonnegative coefficients through their Hessians.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Lorentzian

set_option autoImplicit false

open MvPolynomial Matrix
open MathlibExt.Combinatorics.LorentzianPolynomialsWanted.LorentzianPolynomials

variable {σ : Type*} [Fintype σ]

section Bilinear

variable (A : Matrix σ σ ℝ)

theorem bform_add_left (u u' v : σ → ℝ) : bform A (u + u') v = bform A u v + bform A u' v := by
  simp [bform, add_dotProduct]

theorem bform_add_right (u v v' : σ → ℝ) : bform A u (v + v') = bform A u v + bform A u v' := by
  simp [bform, mulVec_add, dotProduct_add]

theorem bform_sub_left (u u' v : σ → ℝ) : bform A (u - u') v = bform A u v - bform A u' v := by
  simp [bform, sub_dotProduct]

theorem bform_sub_right (u v v' : σ → ℝ) : bform A u (v - v') = bform A u v - bform A u v' := by
  simp [bform, mulVec_sub, dotProduct_sub]

theorem bform_smul_left (c : ℝ) (u v : σ → ℝ) : bform A (c • u) v = c * bform A u v := by
  simp [bform]

theorem bform_smul_right (c : ℝ) (u v : σ → ℝ) : bform A u (c • v) = c * bform A u v := by
  simp [bform, mulVec_smul]

theorem bform_zero_left (v : σ → ℝ) : bform A 0 v = 0 := by simp [bform]

theorem bform_zero_right (u : σ → ℝ) : bform A u 0 = 0 := by simp [bform]

theorem bform_smul (c : ℝ) (u v : σ → ℝ) : bform (c • A) u v = c * bform A u v := by
  simp [bform, smul_mulVec]

theorem bform_single_single [DecidableEq σ] (i j : σ) :
    bform A (Pi.single i 1) (Pi.single j 1) = A i j := by
  simp [bform]

variable {A}

theorem bform_sum {ι : Type*} (s : Finset ι) (M : ι → Matrix σ σ ℝ) (u v : σ → ℝ) :
    bform (∑ i ∈ s, M i) u v = ∑ i ∈ s, bform (M i) u v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bform]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp [bform, add_mulVec, dotProduct_add]

theorem bform_comm (hA : A.IsSymm) (u v : σ → ℝ) : bform A u v = bform A v u := by
  rw [bform, bform, dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_comm]

theorem ne_zero_of_bform_pos {u : σ → ℝ} (hu : 0 < bform A u u) : u ≠ 0 := by
  rintro rfl
  simp [bform] at hu

end Bilinear

attribute [local simp] bform_add_left bform_add_right bform_sub_left bform_sub_right
  bform_smul_left bform_smul_right bform_zero_left bform_zero_right

/-- Reverse Cauchy–Schwarz at `u` from negative semidefiniteness on the `H`-orthogonal
complement of `u`. -/
theorem rcs_of_nonpos {H : Matrix σ σ ℝ} (hH : H.IsSymm) {u : σ → ℝ} (hu : 0 < bform H u u)
    (h : ∀ v, bform H u v = 0 → bform H v v ≤ 0) (v : σ → ℝ) :
    bform H u u * bform H v v ≤ bform H u v ^ 2 := by
  have hw := h (bform H u u • v - bform H u v • u) (by simp; ring)
  simp only [bform_sub_left, bform_sub_right, bform_smul_left, bform_smul_right] at hw
  rw [bform_comm hH v u] at hw
  nlinarith

/-- A symmetric matrix that is negative semidefinite on a hyperplane has at most one positive
eigenvalue. -/
theorem atMostOnePos_of_nonpos_on_ker {H : Matrix σ σ ℝ} (hH : H.IsSymm) (ℓ : σ → ℝ)
    (h : ∀ v, ℓ ⬝ᵥ v = 0 → bform H v v ≤ 0) : AtMostOnePos H := by
  intro u v hu
  refine rcs_of_nonpos hH hu (fun w hw => ?_) v
  by_contra hpos
  push Not at hpos
  have hz := h ((ℓ ⬝ᵥ w) • u - (ℓ ⬝ᵥ u) • w) (by simp [dotProduct_sub, dotProduct_smul]; ring)
  simp only [bform_sub_left, bform_sub_right, bform_smul_left, bform_smul_right] at hz
  rw [bform_comm hH w u, hw] at hz
  have h1 : (ℓ ⬝ᵥ u) ^ 2 * bform H w w ≤ 0 := by nlinarith [sq_nonneg (ℓ ⬝ᵥ w)]
  have h2 : ℓ ⬝ᵥ u = 0 := by
    have : (ℓ ⬝ᵥ u) ^ 2 ≤ 0 := by
      by_contra hc
      push Not at hc
      nlinarith
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm this (sq_nonneg _))
  linarith [h u h2]

theorem StrictLorAt.isUnit [DecidableEq σ] {H : Matrix σ σ ℝ} (hH : H.IsSymm) {u : σ → ℝ}
    (h : StrictLorAt H u) : IsUnit H := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv, hvH⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  have hHv : H *ᵥ v = 0 := by rw [← hH.eq, mulVec_transpose]; exact hvH
  have := h.2 v hv (by simp [bform, hHv])
  simp [bform, hHv] at this

theorem StrictLorAt.atMostOnePos {H : Matrix σ σ ℝ} (hH : H.IsSymm) {u : σ → ℝ}
    (h : StrictLorAt H u) : AtMostOnePos H := by
  refine atMostOnePos_of_nonpos_on_ker hH (u ᵥ* H) fun v hv => ?_
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  · exact (h.2 v hv0 (by rwa [bform, dotProduct_mulVec])).le

/-- A nonsingular symmetric matrix that is negative semidefinite on the `H`-orthogonal
complement of a vector `u` with `uᵀ H u > 0` has the Lorentzian signature witnessed at `u`. -/
theorem strictLorAt_of_nonpos [DecidableEq σ] {H : Matrix σ σ ℝ} (hH : H.IsSymm) (hU : IsUnit H)
    {u : σ → ℝ} (hu : 0 < bform H u u) (h : ∀ v, bform H u v = 0 → bform H v v ≤ 0) :
    StrictLorAt H u := by
  refine ⟨hu, fun v hv huv => lt_of_le_of_ne (h v huv) fun hvv => hv ?_⟩
  have key : ∀ x, bform H v x = 0 := by
    intro x
    have hx' : bform H u (bform H u u • x - bform H u x • u) = 0 := by simp; ring
    set x' := bform H u u • x - bform H u x • u with hx'def
    have hb := h x' hx'
    have hy := h ((1 - bform H x' x') • v + bform H v x' • x') (by simp [huv, hx'])
    simp only [bform_add_left, bform_add_right, bform_smul_left, bform_smul_right] at hy
    rw [hvv, bform_comm hH x' v] at hy
    have ha : bform H v x' = 0 := by
      have : bform H v x' ^ 2 * (2 - bform H x' x') ≤ 0 := by nlinarith
      have h2 : bform H v x' ^ 2 ≤ 0 := by
        by_contra hc
        push Not at hc
        nlinarith
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm h2 (sq_nonneg _))
    rw [hx'def] at ha
    simp only [bform_sub_right, bform_smul_right] at ha
    rw [bform_comm hH v u, huv] at ha
    have : bform H u u * bform H v x = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · linarith
    · exact h0
  have hHv : H *ᵥ v = 0 := by
    funext i
    have := key (Pi.single i 1)
    rw [bform_comm hH, bform] at this
    simpa using this
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hU
  by_contra hv0
  exact hU (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv0, hHv⟩)

theorem AtMostOnePos.strictLorAt [DecidableEq σ] {H : Matrix σ σ ℝ} (hH : H.IsSymm)
    (h : AtMostOnePos H)
    (hU : IsUnit H) {u : σ → ℝ} (hu : 0 < bform H u u) : StrictLorAt H u := by
  refine strictLorAt_of_nonpos hH hU hu fun v hv => ?_
  have := h u v hu
  rw [hv] at this
  nlinarith

theorem StrictLorAt.of_pos {H : Matrix σ σ ℝ} (hH : H.IsSymm) {u u' : σ → ℝ}
    (h : StrictLorAt H u) (hu' : 0 < bform H u' u') : StrictLorAt H u' := by
  classical
  exact (h.atMostOnePos hH).strictLorAt hH (h.isUnit hH) hu'

theorem isClosed_atMostOnePos : IsClosed {H : Matrix σ σ ℝ | AtMostOnePos H} := by
  have hc : ∀ u v : σ → ℝ, Continuous fun H : Matrix σ σ ℝ => bform H u v := fun u v =>
    continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
  have : {H : Matrix σ σ ℝ | AtMostOnePos H} = ⋂ u, ⋂ v,
      ({H | bform H u u ≤ 0} ∪ {H | bform H u u * bform H v v ≤ bform H u v ^ 2}) := by
    ext H
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, AtMostOnePos]
    refine forall_congr' fun u => forall_congr' fun v => ?_
    rw [imp_iff_not_or, not_lt]
  rw [this]
  exact isClosed_iInter fun u => isClosed_iInter fun v =>
    (isClosed_le (hc u u) continuous_const).union
      (isClosed_le ((hc u u).mul (hc v v)) ((hc u v).pow 2))

theorem StrictLorAt.rcs {H : Matrix σ σ ℝ} (hH : H.IsSymm) {u : σ → ℝ} (h : StrictLorAt H u)
    (v : σ → ℝ) : bform H u u * bform H v v ≤ bform H u v ^ 2 :=
  h.atMostOnePos hH u v h.1

/-- The quadratic form `v ↦ (uᵀ H v)² - (uᵀ H u) (vᵀ H v) + (u ⬝ v)²` is positive definite when
`H` has the Lorentzian signature witnessed at `u`. -/
theorem StrictLorAt.pos_quad {H : Matrix σ σ ℝ} (hH : H.IsSymm) {u : σ → ℝ}
    (h : StrictLorAt H u) {v : σ → ℝ} (hv : v ≠ 0) :
    0 < bform H u v ^ 2 - bform H u u * bform H v v + (u ⬝ᵥ v) ^ 2 := by
  have hrcs := h.rcs hH v
  rcases eq_or_ne (u ⬝ᵥ v) 0 with hdot | hdot
  · rw [hdot]
    have hz : bform H u (bform H u u • v - bform H u v • u) = 0 := by simp; ring
    rcases eq_or_ne (bform H u u • v - bform H u v • u) 0 with h0 | h0
    · have hu0 : u ⬝ᵥ u ≠ 0 := by
        rw [Ne, dotProduct_self_eq_zero]
        exact ne_zero_of_bform_pos h.1
      have h1 := congrArg (u ⬝ᵥ ·) h0
      simp only [dotProduct_sub, dotProduct_smul, hdot, smul_eq_mul, mul_zero, zero_sub,
        dotProduct_zero, neg_eq_zero, mul_eq_zero, hu0, or_false] at h1
      rw [h1, zero_smul, sub_zero, smul_eq_zero] at h0
      exact absurd (h0.resolve_left h.1.ne') hv
    · have h2 := h.2 _ h0 hz
      simp only [bform_sub_left, bform_sub_right, bform_smul_left, bform_smul_right] at h2
      rw [bform_comm hH v u] at h2
      have h3 : bform H u u * (bform H u u * bform H v v - bform H u v ^ 2) < 0 := by
        linarith
      have h4 : bform H u u * bform H v v - bform H u v ^ 2 < 0 := by
        by_contra hc
        push Not at hc
        nlinarith [h.1]
      nlinarith
  · have := pow_pos (abs_pos.mpr hdot) 2
    rw [sq_abs] at this
    linarith

theorem rcs_of_pos_quad {H : Matrix σ σ ℝ} (hH : H.IsSymm) {u : σ → ℝ} (hu : 0 < bform H u u)
    (h : ∀ v, v ≠ 0 → 0 < bform H u v ^ 2 - bform H u u * bform H v v + (u ⬝ᵥ v) ^ 2)
    (v : σ → ℝ) : bform H u u * bform H v v ≤ bform H u v ^ 2 := by
  have hu0 : u ⬝ᵥ u ≠ 0 := by
    rw [Ne, dotProduct_self_eq_zero]
    exact ne_zero_of_bform_pos hu
  set v' := v - ((u ⬝ᵥ v) / (u ⬝ᵥ u)) • u with hv'
  have hdot : u ⬝ᵥ v' = 0 := by
    rw [hv', dotProduct_sub, dotProduct_smul, smul_eq_mul]
    field_simp
    ring
  have hinv : bform H u v' ^ 2 - bform H u u * bform H v' v' =
      bform H u v ^ 2 - bform H u u * bform H v v := by
    rw [hv']
    simp only [bform_sub_left, bform_sub_right, bform_smul_left, bform_smul_right]
    rw [bform_comm hH v u]
    ring
  rcases eq_or_ne v' 0 with h0 | h0
  · rw [h0] at hinv
    simp at hinv
    linarith
  · have := h v' h0
    rw [hdot] at this
    linarith

/-- For a nonsingular symmetric matrix and a vector `u` with `uᵀ H u > 0`, the Lorentzian
signature witnessed at `u` is the reverse Cauchy–Schwarz inequality at `u`. -/
theorem strictLorAt_iff_rcs [DecidableEq σ] {H : Matrix σ σ ℝ} (hH : H.IsSymm) (hU : IsUnit H)
    {u : σ → ℝ} (hu : 0 < bform H u u) :
    StrictLorAt H u ↔ ∀ v, bform H u u * bform H v v ≤ bform H u v ^ 2 := by
  refine ⟨StrictLorAt.rcs hH, fun h => strictLorAt_of_nonpos hH hU hu fun v hv => ?_⟩
  have := h v
  rw [hv] at this
  nlinarith

theorem strictLorAt_iff_pos_quad [DecidableEq σ] {H : Matrix σ σ ℝ} (hH : H.IsSymm)
    (hU : IsUnit H) {u : σ → ℝ} (hu : 0 < bform H u u) : StrictLorAt H u ↔
      ∀ v, v ≠ 0 → 0 < bform H u v ^ 2 - bform H u u * bform H v v + (u ⬝ᵥ v) ^ 2 :=
  ⟨fun h _ hv => h.pos_quad hH hv, fun h =>
    (strictLorAt_iff_rcs hH hU hu).2 (rcs_of_pos_quad hH hu h)⟩

/-- The Lorentzian signature propagates along a connected family of nonsingular symmetric
matrices `F w`, witnessed at `w`. -/
theorem strictLorAt_of_isPreconnected [DecidableEq σ] {K : Set (σ → ℝ)} (hK : IsPreconnected K)
    {F : (σ → ℝ) → Matrix σ σ ℝ} (hF : ContinuousOn F K) (hsym : ∀ w ∈ K, (F w).IsSymm)
    (hunit : ∀ w ∈ K, IsUnit (F w)) (hpos : ∀ w ∈ K, 0 < bform (F w) w w) {w₀ : σ → ℝ}
    (hw₀ : w₀ ∈ K) (h₀ : StrictLorAt (F w₀) w₀) : ∀ w ∈ K, StrictLorAt (F w) w := by
  have : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp hK
  have hG : Continuous fun x : K => F x := hF.domRestrict
  have hB : ∀ a b : K → σ → ℝ, Continuous a → Continuous b →
      Continuous fun x : K => bform (F x) (a x) (b x) := fun a b ha hb =>
    ha.dotProduct (hG.matrix_mulVec hb)
  let S : Set K := {x | StrictLorAt (F x) x}
  have hcl : IsClosed S := by
    have : S = ⋂ v, {x : K | bform (F x) x x * bform (F x) v v ≤ bform (F x) x v ^ 2} := by
      ext x
      simp only [S, Set.mem_ofPred_eq, Set.mem_iInter]
      exact strictLorAt_iff_rcs (hsym x x.2) (hunit x x.2) (hpos x x.2)
    rw [this]
    exact isClosed_iInter fun v => isClosed_le
      ((hB _ _ continuous_subtype_val continuous_subtype_val).mul
        (hB _ _ continuous_const continuous_const))
      ((hB _ _ continuous_subtype_val continuous_const).pow 2)
  let q : K × Metric.sphere (0 : σ → ℝ) 1 → ℝ := fun p =>
    bform (F p.1) p.1 p.2 ^ 2 - bform (F p.1) p.1 p.1 * bform (F p.1) p.2 p.2 +
      ((p.1 : σ → ℝ) ⬝ᵥ (p.2 : σ → ℝ)) ^ 2
  have hq : Continuous q := by
    have h1 : Continuous fun p : K × Metric.sphere (0 : σ → ℝ) 1 => (p.1 : σ → ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have h2 : Continuous fun p : K × Metric.sphere (0 : σ → ℝ) 1 => (p.2 : σ → ℝ) :=
      continuous_subtype_val.comp continuous_snd
    have hG' : Continuous fun p : K × Metric.sphere (0 : σ → ℝ) 1 => F p.1 :=
      hG.comp continuous_fst
    have hB' : ∀ a b : K × Metric.sphere (0 : σ → ℝ) 1 → σ → ℝ, Continuous a → Continuous b →
        Continuous fun p => bform (F p.1) (a p) (b p) := fun a b ha hb =>
      ha.dotProduct (hG'.matrix_mulVec hb)
    exact (((hB' _ _ h1 h2).pow 2).sub ((hB' _ _ h1 h1).mul (hB' _ _ h2 h2))).add
      ((h1.dotProduct h2).pow 2)
  have hop : IsOpen S := by
    have : Sᶜ = Prod.fst '' {p | q p ≤ 0} := by
      ext x
      simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_image, Prod.exists,
        exists_and_right, exists_eq_right, Subtype.exists, Metric.mem_sphere, dist_zero_right,
        strictLorAt_iff_pos_quad (hsym x x.2) (hunit x x.2) (hpos x x.2), q]
      constructor
      · intro hx
        push Not at hx
        obtain ⟨v, hv, hle⟩ := hx
        refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
        · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
        · simp only [bform_smul_left, bform_smul_right, dotProduct_smul, smul_eq_mul]
          have : 0 ≤ ‖v‖⁻¹ ^ 2 := sq_nonneg _
          nlinarith [mul_nonpos_iff.mpr (Or.inl ⟨this, hle⟩)]
      · rintro ⟨v, hv, hle⟩ hall
        have hv0 : v ≠ 0 := by
          rintro rfl
          simp at hv
        exact absurd (hall v hv0) (not_lt.mpr hle)
    rw [← isClosed_compl_iff, this]
    exact isClosedMap_fst_of_compactSpace _ (isClosed_le hq continuous_const)
  intro w hw
  rcases isClopen_iff.mp ⟨hcl, hop⟩ with h | h
  · have : (⟨w₀, hw₀⟩ : K) ∈ S := h₀
    rw [h] at this
    exact absurd this (Set.notMem_empty _)
  · have : (⟨w, hw⟩ : K) ∈ S := h ▸ Set.mem_univ _
    exact this

section Hessian

variable {n : ℕ}

theorem hessian_isSymm {n : ℕ} (f : H n 2) : f.hessian.IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  by_cases h : i = j
  · subst h
    rfl
  · simp [H.hessian, h, Ne.symm h, add_comm]

theorem pderiv_pderiv_eq_C (f : H n 2) (i j : Fin n) :
    pderiv i (pderiv j f.1) = C (f.hessian i j) := by
  have hom : (pderiv i (pderiv j f.1)).IsHomogeneous 0 :=
    (((mem_homogeneousSubmodule _ _).mp f.2).pderiv (i := j)).pderiv (i := i)
  rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hom
  rw [hom, coeff_pderiv, coeff_pderiv]
  congr 1
  simp only [zero_add, Finsupp.coe_zero, Pi.zero_apply, CharP.cast_eq_zero, mul_one, H.hessian]
  by_cases h : i = j
  · subst h
    simp only [ite_true, ← Finsupp.single_add, Finsupp.single_eq_same]
    norm_num
    ring
  · simp [h]

theorem hessAt_eq_hessian {n : ℕ} (f : H n 2) (w : Fin n → ℝ) : hessAt f.1 w = f.hessian := by
  ext i j
  simp [hessAt, pderiv_pderiv_eq_C]

theorem pderiv_eq_sum_hessian (f : H n 2) (i : Fin n) :
    pderiv i f.1 = ∑ j, X j * C (f.hessian j i) := by
  have h1 := (((mem_homogeneousSubmodule _ _).mp f.2).pderiv (i := i)).sum_X_mul_pderiv
  simp only [pderiv_pderiv_eq_C] at h1
  simpa using h1.symm

/-- A quadratic form is half of the quadratic form of its Hessian. -/
theorem two_smul_eq_sum_hessian (f : H n 2) :
    (2 : ℕ) • f.1 = ∑ i, X i * ∑ j, X j * C (f.hessian j i) := by
  rw [← ((mem_homogeneousSubmodule _ _).mp f.2).sum_X_mul_pderiv]
  simp only [pderiv_eq_sum_hessian]

theorem bform_hessian_self {n : ℕ} (f : H n 2) (u : Fin n → ℝ) :
    bform f.hessian u u = 2 * eval u f.1 := by
  have h := congrArg (eval u) (two_smul_eq_sum_hessian f)
  simp only [nsmul_eq_mul, map_mul, map_natCast, map_sum, eval_X, eval_C] at h
  rw [Nat.cast_ofNat] at h
  rw [h, bform, dotProduct]
  simp only [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(hessian_isSymm f).apply j i]
  ring

theorem two_mul_aeval_eq_sum_hessian (f : H n 2) (z : Fin n → ℂ) :
    2 * aeval z f.1 = ∑ i, z i * ∑ j, z j * (f.hessian j i : ℂ) := by
  have h := congrArg (aeval z) (two_smul_eq_sum_hessian f)
  simpa [nsmul_eq_mul, map_sum, aeval_X, aeval_C] using h

/-- A polynomial with nonnegative coefficients that is nonpositive at a point with positive
coordinates is zero. -/
theorem eq_zero_of_eval_nonpos {p : MvPolynomial (Fin n) ℝ} (hp : ∀ m, 0 ≤ p.coeff m)
    {b : Fin n → ℝ} (hb : ∀ i, 0 < b i) (h : eval b p ≤ 0) : p = 0 := by
  rw [eval_eq'] at h
  have hterm : ∀ d ∈ p.support, 0 ≤ p.coeff d * ∏ i, b i ^ d i := fun d _ =>
    mul_nonneg (hp d) (Finset.prod_nonneg fun i _ => pow_nonneg (hb i).le _)
  have hsum := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp
    (le_antisymm h (Finset.sum_nonneg hterm))
  by_contra hne
  obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp hne)
  rcases mul_eq_zero.mp (hsum d hd) with h1 | h1
  · exact (MvPolynomial.mem_support_iff.mp hd) h1
  · exact (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hb i).ne') h1

end Hessian

section Spectral

variable [DecidableEq σ] {A : Matrix σ σ ℝ}

private theorem bform_eq_sum_eigenvalues (hA : A.IsHermitian) (x y : σ → ℝ) :
    bform A x y = ∑ k, hA.eigenvalues k *
      ((star (hA.eigenvectorUnitary : Matrix σ σ ℝ)) *ᵥ x) k *
      ((star (hA.eigenvectorUnitary : Matrix σ σ ℝ)) *ᵥ y) k := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, bform, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  simp only [dotProduct, mulVec_diagonal, Function.comp_apply, RCLike.ofReal_real_eq_id, id]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem card_filter_roots_charpoly (hA : A.IsHermitian) :
    (A.charpoly.roots.filter (0 < ·)).card =
      (Finset.univ.filter fun i => 0 < hA.eigenvalues i).card := by
  rw [hA.roots_charpoly_eq_eigenvalues, Multiset.filter_map, Multiset.card_map]
  simp [Finset.card_def, Finset.filter_val, RCLike.ofReal_real_eq_id]

private theorem isUnit_iff_eigenvalues_ne_zero (hA : A.IsHermitian) :
    IsUnit A ↔ ∀ i, hA.eigenvalues i ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hA.det_eq_prod_eigenvalues]
  simp [Finset.prod_ne_zero_iff]

/-- A real symmetric matrix is nonsingular with exactly one positive eigenvalue, counted with
multiplicity, exactly when it has the Lorentzian signature witnessed at some vector. -/
theorem isUnit_and_card_pos_roots_iff (hA : A.IsSymm) :
    (IsUnit A ∧ (A.charpoly.roots.filter (0 < ·)).card = 1) ↔ ∃ u, StrictLorAt A u := by
  have hH : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  rw [card_filter_roots_charpoly hH, isUnit_iff_eigenvalues_ne_zero hH]
  set U : Matrix σ σ ℝ := (hH.eigenvectorUnitary : Matrix σ σ ℝ) with hUdef
  set c : (σ → ℝ) → σ → ℝ := fun x => star U *ᵥ x with hc
  set ev := hH.eigenvalues
  have hB : ∀ x y, bform A x y = ∑ k, ev k * c x k * c y k := bform_eq_sum_eigenvalues hH
  have hcU : ∀ e, c (U *ᵥ e) = e := fun e => by
    simp only [hc, mulVec_mulVec, U, Unitary.coe_star_mul_self, one_mulVec]
  have hc0 : ∀ x, c x = 0 → x = 0 := fun x hx => by
    have : U *ᵥ c x = x := by
      simp only [hc, U]
      rw [mulVec_mulVec, Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2, one_mulVec]
    rw [← this, hx, mulVec_zero]
  have hBe : ∀ i j, bform A (U *ᵥ Pi.single i 1) (U *ᵥ Pi.single j 1) =
      if i = j then ev i else 0 := fun i j => by
    rw [hB, hcU, hcU]
    by_cases h : i = j
    · subst h
      simp [Pi.single_apply]
    · simp [Pi.single_apply, h, Ne.symm h]
  constructor
  · rintro ⟨hne, hcard⟩
    obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard
    have hpos : 0 < ev i₀ := by
      have : i₀ ∈ Finset.univ.filter fun i => 0 < ev i := by
        rw [hi₀]
        exact Finset.mem_singleton_self _
      exact (Finset.mem_filter.mp this).2
    have hneg : ∀ j, j ≠ i₀ → ev j < 0 := fun j hj => by
      have : j ∉ Finset.univ.filter fun i => 0 < ev i := by
        rw [hi₀]
        exact Finset.notMem_singleton.mpr hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this
      exact lt_of_le_of_ne this (hne j)
    refine ⟨U *ᵥ Pi.single i₀ 1, by rw [hBe]; simpa using hpos, fun v hv huv => ?_⟩
    rw [hB, hcU] at huv
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at huv
    have hci : c v i₀ = 0 := by
      rcases mul_eq_zero.mp huv with h | h
      · exact absurd h hpos.ne'
      · exact h
    obtain ⟨k, hk⟩ : ∃ k, c v k ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hv (hc0 v (funext hcon))
    rw [hB]
    have hki : k ≠ i₀ := fun h => hk (h ▸ hci)
    refine Finset.sum_neg' (fun j _ => ?_) ⟨k, Finset.mem_univ _, ?_⟩
    · by_cases hj : j = i₀
      · subst hj
        rw [hci]
        simp
      · have := hneg j hj
        nlinarith [mul_self_nonneg (c v j)]
    · have := hneg k hki
      have : 0 < c v k * c v k := mul_self_pos.mpr hk
      nlinarith
  · rintro ⟨u, hu⟩
    have hU : IsUnit A := hu.isUnit hA
    refine ⟨(isUnit_iff_eigenvalues_ne_zero hH).mp hU, le_antisymm ?_ ?_⟩
    · rw [Finset.card_le_one]
      intro i hi j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      by_contra hij
      have := hu.atMostOnePos hA (U *ᵥ Pi.single i 1) (U *ᵥ Pi.single j 1)
        (by rw [hBe]; simpa using hi)
      simp only [hBe, ↓reduceIte, hij] at this
      nlinarith
    · rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro h
      have h1 := hu.1
      rw [hB] at h1
      obtain ⟨k, -, hk⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
        (f := fun _ => (0 : ℝ)) (by simpa using h1)
      have := h (Finset.mem_univ k)
      push Not at this
      nlinarith [mul_self_nonneg (c u k)]

end Spectral

section Complex

private theorem re_sum_mul_sum {A : Matrix σ σ ℝ} (z : σ → ℂ) :
    (∑ i, z i * ∑ j, z j * (A j i : ℂ)).re =
      bform Aᵀ (fun i => (z i).re) (fun i => (z i).re) -
        bform Aᵀ (fun i => (z i).im) (fun i => (z i).im) := by
  simp only [Complex.re_sum, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, bform, dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib,
    transpose_apply, mul_zero, sub_zero]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem im_sum_mul_sum {A : Matrix σ σ ℝ} (z : σ → ℂ) :
    (∑ i, z i * ∑ j, z j * (A j i : ℂ)).im =
      bform Aᵀ (fun i => (z i).re) (fun i => (z i).im) +
        bform Aᵀ (fun i => (z i).im) (fun i => (z i).re) := by
  simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, bform, dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib,
    transpose_apply, mul_zero, sub_zero, zero_add, Complex.mul_re]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end Complex

/-- **Strictly Lorentzian quadratic forms** (Brändén and Huh, Lemma 2.5): a quadratic form is
strictly Lorentzian exactly when its coefficients are positive and its Hessian has the Lorentzian
signature. -/
theorem mem_strict_two_iff {n : ℕ} (f : H n 2) :
    f ∈ Ŀ n 2 ↔ f ∈ P n 2 ∧ ∃ u, StrictLorAt f.hessian u := by
  change f ∈ P n 2 ∧ _ ↔ _
  rw [isUnit_and_card_pos_roots_iff (hessian_isSymm f)]

/-- **Stable quadratic forms** (Brändén and Huh, Lemma 2.5): a quadratic form with nonnegative
coefficients is stable exactly when its Hessian has at most one positive eigenvalue. -/
theorem mem_L_two_iff {n : ℕ} (f : H n 2) :
    f ∈ L n 2 ↔ (∀ m, 0 ≤ f.1.coeff m) ∧ AtMostOnePos f.hessian := by
  have hsymm := hessian_isSymm f
  have hT : f.hessianᵀ = f.hessian := hsymm.eq
  change IsStable f.1 ∧ _ ↔ _
  refine ⟨fun ⟨hst, hnn⟩ => ⟨hnn, ?_⟩, fun ⟨hnn, hA⟩ => ⟨?_, hnn⟩⟩
  · rcases hst with h0 | hst
    · intro u v hu
      exfalso
      have : f.hessian = 0 := by
        ext i j
        by_cases h : i = j <;> simp [H.hessian, h0, h]
      simp [this, bform] at hu
    · by_contra hA
      set one : Fin n → ℝ := fun _ => 1 with hone
      have h1 : 0 < bform f.hessian one one := by
        rw [bform_hessian_self]
        by_contra hle
        push Not at hle
        have := eq_zero_of_eval_nonpos hnn (b := one) (fun _ => one_pos) (by linarith)
        exact hst (fun _ => UpperHalfPlane.I) (by simp [this])
      obtain ⟨v, hv0, hvpos⟩ : ∃ v, bform f.hessian one v = 0 ∧ 0 < bform f.hessian v v := by
        by_contra hc
        push Not at hc
        exact hA (atMostOnePos_of_nonpos_on_ker hsymm (one ᵥ* f.hessian) fun v hv =>
          hc v (by rwa [bform, dotProduct_mulVec]))
      set s := Real.sqrt (bform f.hessian one one / bform f.hessian v v) with hs_def
      have hs : s ^ 2 * bform f.hessian v v = bform f.hessian one one := by
        rw [Real.sq_sqrt (div_nonneg h1.le hvpos.le)]
        field_simp
      let z : Fin n → UpperHalfPlane := fun i => ⟨(s * v i : ℂ) + Complex.I, by simp⟩
      have hre : (fun i => ((((↑) : UpperHalfPlane → ℂ) ∘ z) i).re) = s • v := by
        funext i
        simp [z]
      have him : (fun i => ((((↑) : UpperHalfPlane → ℂ) ∘ z) i).im) = one := by
        funext i
        simp [z, one]
      apply hst z
      have h2 : (2 : ℂ) * aeval (((↑) : UpperHalfPlane → ℂ) ∘ z) f.1 = 0 := by
        rw [two_mul_aeval_eq_sum_hessian]
        apply Complex.ext
        · rw [re_sum_mul_sum, hre, him, hT]
          simp only [bform_smul_left, bform_smul_right, Complex.zero_re]
          linarith
        · rw [im_sum_mul_sum, hre, him, hT]
          simp only [bform_smul_left, bform_smul_right, Complex.zero_im]
          rw [bform_comm hsymm v one, hv0]
          ring
      simpa using h2
  · rcases eq_or_ne f.1 0 with h0 | h0
    · exact Or.inl h0
    right
    intro z hz
    have hb : ∀ i, 0 < ((((↑) : UpperHalfPlane → ℂ) ∘ z) i).im := fun i => (z i).im_pos
    have h2 : (2 : ℂ) * aeval (((↑) : UpperHalfPlane → ℂ) ∘ z) f.1 = 0 := by rw [hz, mul_zero]
    rw [two_mul_aeval_eq_sum_hessian] at h2
    have hre := congrArg Complex.re h2
    have him := congrArg Complex.im h2
    rw [re_sum_mul_sum, hT, Complex.zero_re] at hre
    rw [im_sum_mul_sum, hT, Complex.zero_im, bform_comm hsymm (fun i => _)] at him
    set a := fun i => ((((↑) : UpperHalfPlane → ℂ) ∘ z) i).re
    set b := fun i => ((((↑) : UpperHalfPlane → ℂ) ∘ z) i).im
    rcases lt_or_ge 0 (bform f.hessian b b) with hbb | hbb
    · have := hA b a hbb
      nlinarith
    · exact h0 (eq_zero_of_eval_nonpos hnn hb (by rw [bform_hessian_self] at hbb; linarith))

end MathlibExt.Combinatorics.Lorentzian
