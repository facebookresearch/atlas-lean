/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.CommonLyapunovCertificate
public import Mathlib.Algebra.Order.Star.Real

/-!
# Tests for common Lyapunov certificates

* A family with a matrix that fixes a nonzero vector admits no certificate, in any class and of any
  complexity; in particular the identity matrix of positive order admits none.
* Complexity `0` admits no certificate in the polynomial class and in the two quadratic classes.
* Non-vacuity: for the one-matrix family `(1/2) I`, the squared Euclidean norm `x ↦ x ⬝ᵥ x` is a
  certificate as a homogeneous polynomial of degree `2`, as the maximum of one positive definite
  quadratic form and as the minimum of one; on `ℝ¹`, `x ↦ |x₀|` is a polytopic certificate of
  complexity at most `4`, through the bound of a face number of `conv t` by the number of subsets
  of `t`.
-/

open Matrix MathlibExt.Geometry.Polytope

namespace MathlibExtTest.LinearAlgebra.Matrix.CommonLyapunovCertificate

variable {ι : Type*} {n : ℕ}

/-- A matrix of the family that fixes a nonzero vector rules out every certificate. -/
theorem not_of_mulVec_eq_self (A : ι → Matrix (Fin n) (Fin n) ℝ) (C : LyapunovCertificateClass)
    (d : ℕ) (V : (Fin n → ℝ) → ℝ) {i : ι} {x : Fin n → ℝ} (hx : x ≠ 0) (hfix : A i *ᵥ x = x) :
    ¬ IsCommonLyapunovCertificate A C d V := by
  rintro ⟨-, -, -, hdec⟩
  have h := hdec i x hx
  rw [hfix] at h
  exact lt_irrefl _ h

/-- The identity matrix of positive order admits no certificate. -/
example (C : LyapunovCertificateClass) (d : ℕ) (V : (Fin (n + 1) → ℝ) → ℝ) :
    ¬ IsCommonLyapunovCertificate (fun _ : Unit ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))
      C d V :=
  not_of_mulVec_eq_self _ C d V (i := ()) (x := fun _ ↦ 1)
    (fun h ↦ one_ne_zero (congrFun h 0)) (one_mulVec _)

/-- Complexity `0` admits no polynomial certificate: the degree is positive. -/
example (A : ι → Matrix (Fin n) (Fin n) ℝ) (V : (Fin n → ℝ) → ℝ) :
    ¬ IsCommonLyapunovCertificate A .polynomial 0 V := by
  rintro ⟨⟨p, k, -, hk, -, hkd, -⟩, -⟩
  omega

/-- Complexity `0` admits no maximum of quadratic forms: there is at least one form. -/
example (A : ι → Matrix (Fin n) (Fin n) ℝ) (V : (Fin n → ℝ) → ℝ) :
    ¬ IsCommonLyapunovCertificate A .maxOfQuadratics 0 V := by
  rintro ⟨⟨s, P, hs, hsd, -⟩, -⟩
  omega

/-- Complexity `0` admits no minimum of quadratic forms: there is at least one form. -/
example (A : ι → Matrix (Fin n) (Fin n) ℝ) (V : (Fin n → ℝ) → ℝ) :
    ¬ IsCommonLyapunovCertificate A .minOfQuadratics 0 V := by
  rintro ⟨⟨s, P, hs, hsd, -⟩, -⟩
  omega

/-- The matrix `(1/2) I`. -/
noncomputable abbrev halfIdentity (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := (2⁻¹ : ℝ) • 1

/-- The squared Euclidean norm vanishes at `0`, is positive away from `0` and decreases strictly
along `(1/2) I`. -/
theorem dotProduct_self_lyapunov :
    (0 : Fin n → ℝ) ⬝ᵥ 0 = 0 ∧ (∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ x) ∧
      ∀ _ : Unit, ∀ x : Fin n → ℝ, x ≠ 0 →
        (halfIdentity n *ᵥ x) ⬝ᵥ (halfIdentity n *ᵥ x) < x ⬝ᵥ x := by
  have hpos : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ x := fun x hx ↦ by
    simpa using dotProduct_self_star_pos_iff.2 hx
  refine ⟨by simp, hpos, fun _ x hx ↦ ?_⟩
  have h := hpos x hx
  simp only [halfIdentity, smul_mulVec, one_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  nlinarith

/-- The squared Euclidean norm is a polynomial certificate of degree `2` for `(1/2) I`. -/
example : IsCommonLyapunovCertificate (fun _ : Unit ↦ halfIdentity n) .polynomial 2
    (fun x ↦ x ⬝ᵥ x) := by
  refine ⟨⟨∑ i, MvPolynomial.X i ^ 2, 2,
    MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ MvPolynomial.isHomogeneous_X_pow i 2,
    two_pos, even_two, le_rfl, fun x ↦ ?_⟩, dotProduct_self_lyapunov⟩
  simp [dotProduct, sq]

/-- The squared Euclidean norm is the maximum of one positive definite quadratic form, a
certificate of complexity `1` for `(1/2) I`. -/
example : IsCommonLyapunovCertificate (fun _ : Unit ↦ halfIdentity n) .maxOfQuadratics 1
    (fun x ↦ x ⬝ᵥ x) :=
  ⟨⟨1, fun _ ↦ 1, one_pos, le_rfl, fun _ ↦ PosDef.one, fun x ↦ by simp⟩,
    dotProduct_self_lyapunov⟩

/-- The squared Euclidean norm is the minimum of one positive definite quadratic form, a
certificate of complexity `1` for `(1/2) I`. -/
example : IsCommonLyapunovCertificate (fun _ : Unit ↦ halfIdentity n) .minOfQuadratics 1
    (fun x ↦ x ⬝ᵥ x) :=
  ⟨⟨1, fun _ ↦ 1, one_pos, le_rfl, fun _ ↦ PosDef.one, fun x ↦ by simp⟩,
    dotProduct_self_lyapunov⟩

/-- A face number of `conv t` is at most the number of subsets of `t`: every face of `conv t` is the
convex hull of the points of `t` it contains. -/
theorem faceNumber_le_two_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (t : Finset E)
    (k : ℕ) : faceNumber t k ≤ 2 ^ t.card := by
  classical
  have hsub : faces t ⊆ (fun u : Finset E ↦ convexHull ℝ (u : Set E)) '' (t.powerset : Set _) := by
    intro F hF
    refine ⟨t.filter (· ∈ F),
      Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.filter_subset _ _)), ?_⟩
    have hcoe : ((t.filter (· ∈ F) : Finset E) : Set E) = F ∩ t := by
      ext y
      simp [and_comm]
    change convexHull ℝ ((t.filter (· ∈ F) : Finset E) : Set E) = F
    rw [hcoe]
    exact (eq_convexHull_inter_of_mem_faces hF).symm
  calc faceNumber t k ≤ (faces t).ncard :=
        Set.ncard_le_ncard (fun F hF ↦ hF.1) (faces_finite t)
    _ ≤ ((fun u : Finset E ↦ convexHull ℝ (u : Set E)) '' (t.powerset : Set _)).ncard :=
        Set.ncard_le_ncard hsub ((t.powerset.finite_toSet).image _)
    _ ≤ (t.powerset : Set (Finset E)).ncard := Set.ncard_image_le t.powerset.finite_toSet
    _ = 2 ^ t.card := by rw [Set.ncard_coe_finset, Finset.card_powerset]

/-- Non-vacuity of the polytopic class: on `ℝ¹`, `x ↦ |x₀|` is the maximum of one absolute linear
form, its unit sublevel set is the segment `conv {-1, 1}`, and it is a polytopic certificate for
`(1/2) I` of complexity at most `4`, the number of subsets of `{-1, 1}`. -/
example : IsCommonLyapunovCertificate (fun _ : Unit ↦ halfIdentity 1) .polytopic 4
    (fun x ↦ |x 0|) := by
  classical
  have hext : ∀ x y : Fin 1 → ℝ, x 0 = y 0 → x = y := fun x y h ↦ by
    funext i
    rwa [Subsingleton.elim i 0]
  refine ⟨⟨1, fun _ _ ↦ 1, ?_, fun x ↦ by simp [dotProduct],
    {fun _ ↦ -1, fun _ ↦ 1}, ?_, ?_⟩, by simp, fun x hx ↦ ?_, fun _ x hx ↦ ?_⟩
  · refine Submodule.eq_top_iff'.2 fun v ↦ ?_
    have hv : v = v 0 • (fun _ ↦ (1 : ℝ)) := hext _ _ (by simp)
    rw [hv]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  · rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair]
    ext x
    constructor
    · rintro ⟨p, q, hp, hq, hpq, rfl⟩
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · intro hx
      obtain ⟨h1, h2⟩ := abs_le.1 (show |x 0| ≤ 1 from hx)
      refine ⟨(1 - x 0) / 2, (1 + x 0) / 2, by linarith, by linarith, by ring, hext _ _ ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  · exact (faceNumber_le_two_pow _ _).trans
      (Nat.pow_le_pow_right two_pos Finset.card_le_two)
  · exact abs_pos.2 fun h ↦ hx (hext _ _ (by simpa using h))
  · have h0 : x 0 ≠ 0 := fun h ↦ hx (hext _ _ (by simpa using h))
    have h := abs_pos.2 h0
    simp only [halfIdentity, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul, abs_mul]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    linarith

end MathlibExtTest.LinearAlgebra.Matrix.CommonLyapunovCertificate
