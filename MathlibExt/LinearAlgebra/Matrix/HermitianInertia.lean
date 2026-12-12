/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Positive and negative indices of complex Hermitian matrices

We first count positive coordinates in a real diagonalization by congruence. The spectral
theorem then identifies the resulting index with a count of eigenvalues, not just diagonal
entries. Applying the same argument to the negative of the matrix gives the negative index.
-/

@[expose] public section

namespace Matrix

variable {n : Type*} [Fintype n] {A : Matrix n n ℂ}

/-- **Dimensions of positive subspaces.** For a complex Hermitian matrix $A$, take the set of
complex dimensions of subspaces on which $x^*Ax$ is positive for every nonzero $x$.

For an arbitrary complex square matrix we use the real part of $x^*Ax$. The definition also
allows an empty index set.

See also S. Treil, *Linear Algebra Done Wrong* (2017), Chapter 7, §3.
-/
def positiveSubspaceDims (A : Matrix n n ℂ) : Set ℕ :=
  {k | ∃ V : Submodule ℂ (n → ℂ), Module.finrank ℂ V = k ∧
    ∀ x ∈ V, x ≠ 0 → 0 < (star x ⬝ᵥ A *ᵥ x).re}

variable [DecidableEq n]

private lemma re_form_diagonal (d : n → ℝ) (x : n → ℂ) :
    (star x ⬝ᵥ diagonal (fun i ↦ (d i : ℂ)) *ᵥ x).re = ∑ i, d i * Complex.normSq (x i) := by
  simp only [dotProduct, mulVec_diagonal, Complex.re_sum, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul,
    Complex.ofReal_re]

private lemma isGreatest_diagonal (d : n → ℝ) :
    IsGreatest (diagonal (fun i ↦ (d i : ℂ))).positiveSubspaceDims {i | 0 < d i}.ncard := by
  classical
  let s : Set n := {i | 0 < d i}
  constructor
  · refine ⟨Pi.spanSubset ℂ s, Pi.dim_spanSubset, fun x hx hx₀ ↦ ?_⟩
    have hsign (i : n) (hi : x i ≠ 0) : 0 < d i := by
      by_contra h
      exact hi (Pi.mem_spanSubset_iff.mp hx i h)
    rw [re_form_diagonal]
    apply Finset.sum_pos'
    · intro i _
      by_cases hi : x i = 0
      · simp [hi]
      · exact mul_nonneg (hsign i hi).le (Complex.normSq_nonneg _)
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx₀
      exact ⟨i, Finset.mem_univ _, mul_pos (hsign i hi) (Complex.normSq_pos.mpr hi)⟩
  · rintro _ ⟨V, rfl, hV⟩
    -- Projection to the positive coordinates is injective on any positive subspace.
    let p : V →ₗ[ℂ] (s → ℂ) := (LinearMap.pi fun i : s ↦ LinearMap.proj i.val).comp V.subtype
    have hp : Function.Injective p := by
      apply (injective_iff_map_eq_zero p).2
      intro x hx
      by_contra h
      have hpos := hV x x.property (by simpa using h)
      rw [re_form_diagonal] at hpos
      refine hpos.not_ge (Finset.sum_nonpos fun i _ ↦ ?_)
      by_cases hi : i ∈ s
      · have hz : (x : n → ℂ) i = 0 := congrFun hx ⟨i, hi⟩
        simp [hz]
      · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hi) (Complex.normSq_nonneg _)
    simpa only [Module.finrank_pi, Fintype.card_eq_nat_card, Nat.card_coe_set_eq] using
      LinearMap.finrank_le_finrank_of_injective hp

private lemma positiveSubspaceDims_congr (P : Matrix n n ℂ) (hP : IsUnit P.det) :
    (Pᴴ * A * P).positiveSubspaceDims = A.positiveSubspaceDims := by
  let e := P.toLinearEquiv (Pi.basisFun ℂ n) hP
  have he (x : n → ℂ) : e x = P *ᵥ x := by simp [e, toLinearEquiv_apply, toLin_eq_toLin']
  have hform (x : n → ℂ) : star x ⬝ᵥ (Pᴴ * A * P) *ᵥ x = star (e x) ⬝ᵥ A *ᵥ e x := by
    rw [he, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
  ext k
  constructor
  · rintro ⟨V, rfl, hV⟩
    refine ⟨V.map e.toLinearMap, e.finrank_map_eq V, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ hne
    change 0 < (star (e x) ⬝ᵥ A *ᵥ e x).re
    rw [← hform]
    exact hV x hx (fun h ↦ hne (by simp [h]))
  · rintro ⟨V, rfl, hV⟩
    refine ⟨V.map e.symm.toLinearMap, e.symm.finrank_map_eq V, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ hne
    rw [hform]
    simpa using hV x hx (fun h ↦ hne (by simp [h]))

private lemma isGreatest_of_diagonalization (P : Matrix n n ℂ) (hP : IsUnit P.det)
    (d : n → ℝ) (h : Pᴴ * A * P = diagonal (fun i ↦ (d i : ℂ))) :
    IsGreatest A.positiveSubspaceDims {i | 0 < d i}.ncard := by
  rw [← positiveSubspaceDims_congr P hP, h]
  exact isGreatest_diagonal d

/-- **Inertia from a diagonalization by congruence.** Suppose a complex change of coordinates
$P$ is invertible and $P^* A P$ is diagonal with real entries $d_i$. The numbers of positive
and negative $d_i$ are the largest complex dimensions of subspaces on which $x^*Ax$ is,
respectively, strictly positive or strictly negative away from zero.

Proved here; the statement includes the empty matrix.

See also S. Treil, *Linear Algebra Done Wrong* (2017), Chapter 7, §3.
-/
theorem isGreatest_positiveSubspaceDims_of_diagonalization (P : Matrix n n ℂ) (hP : IsUnit P.det)
    (d : n → ℝ) (h : Pᴴ * A * P = diagonal (fun i ↦ (d i : ℂ))) :
    IsGreatest A.positiveSubspaceDims {i | 0 < d i}.ncard ∧
      IsGreatest (-A).positiveSubspaceDims {i | d i < 0}.ncard := by
  refine ⟨isGreatest_of_diagonalization P hP d h, ?_⟩
  have hneg : Pᴴ * (-A) * P = diagonal (fun i ↦ ((-d i : ℝ) : ℂ)) := by
    simp only [mul_neg, neg_mul, h, Complex.ofReal_neg, ← diagonal_neg]
  simpa using isGreatest_of_diagonalization P hP (fun i ↦ -d i) hneg

/-- **Extremal dimensions from the Hermitian spectrum.** For a complex Hermitian matrix $A$,
the largest dimensions of complex subspaces on which $x^*Ax$ is positive or negative for
every nonzero $x$ are the counts, with multiplicity, of its positive or negative eigenvalues,
respectively.

Source: Y. Nakatsukasa and V. Noferini, *Inertia laws and localization of real eigenvalues for
generalized indefinite eigenvalue problems*, Linear Algebra and its Applications 578 (2019),
272–296, [DOI](https://doi.org/10.1016/j.laa.2019.05.010), read in
[arXiv:1711.00495v1](https://arxiv.org/pdf/1711.00495v1),
§1, proof of Theorem 1, identify the positive eigenvalue count with the maximal dimension of a
positive subspace. The negative count is proved here.

Source: S. Axler, *Linear Algebra Done Right*, 4th ed.,
[§7B, 7.31, p. 246](https://linear.axler.net/LADR4e.pdf#page=260), for unitary diagonalization
of normal operators on nonzero finite-dimensional complex inner product spaces.

See also S. Treil, *Linear Algebra Done Wrong* (2017), Chapter 7, §3.
-/
theorem IsHermitian.isGreatest_positiveSubspaceDims (hA : A.IsHermitian) :
    IsGreatest A.positiveSubspaceDims {i | 0 < hA.eigenvalues i}.ncard ∧
      IsGreatest (-A).positiveSubspaceDims {i | hA.eigenvalues i < 0}.ncard := by
  apply isGreatest_positiveSubspaceDims_of_diagonalization (hA.eigenvectorUnitary : Matrix n n ℂ)
    ((isUnit_iff_isUnit_det _).mp Unitary.isUnit_coe) hA.eigenvalues
  simpa only [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose, Function.comp_def,
    RCLike.ofReal_eq_complex_ofReal] using hA.conjStarAlgAut_star_eigenvectorUnitary

/-- **Congruence preserves Hermitian inertia.** If $A$ is a complex Hermitian matrix and $P$ is
invertible, the counts of positive, negative and zero eigenvalues agree for $P^* A P$ and $A$,
with multiplicity in each count.

Source: Y. Nakatsukasa and V. Noferini, *Inertia laws and localization of real eigenvalues for
generalized indefinite eigenvalue problems*, Linear Algebra and its Applications 578 (2019),
272–296, [DOI](https://doi.org/10.1016/j.laa.2019.05.010), read in
[arXiv:1711.00495v1](https://arxiv.org/pdf/1711.00495v1),
§1, equation (1) and the forward direction of Theorem 1, give invariance of the three inertia
counts under congruence. The empty-matrix case is included here.

See also S. Treil, *Linear Algebra Done Wrong* (2017), Chapter 7, §3.
-/
theorem IsHermitian.card_eigenvalues_sign_congr (hA : A.IsHermitian) (P : Matrix n n ℂ)
    (hP : IsUnit P.det) :
    let hB := isHermitian_conjTranspose_mul_mul P hA
    {i | 0 < hB.eigenvalues i}.ncard = {i | 0 < hA.eigenvalues i}.ncard ∧
      {i | hB.eigenvalues i < 0}.ncard = {i | hA.eigenvalues i < 0}.ncard ∧
      {i | hB.eigenvalues i = 0}.ncard = {i | hA.eigenvalues i = 0}.ncard := by
  have hB := (isHermitian_conjTranspose_mul_mul P hA).isGreatest_positiveSubspaceDims
  rw [positiveSubspaceDims_congr P hP, ← neg_mul, ← mul_neg, positiveSubspaceDims_congr P hP] at hB
  refine ⟨hB.1.unique hA.isGreatest_positiveSubspaceDims.1,
    hB.2.unique hA.isGreatest_positiveSubspaceDims.2, ?_⟩
  have nullity {M : Matrix n n ℂ} (hM : M.IsHermitian) :
      {i | hM.eigenvalues i = 0}.ncard = Nat.card n - M.rank := by
    classical
    rw [hM.rank_eq_card_non_zero_eigs, Fintype.card_eq_nat_card]
    simpa only [Set.compl_ofPred, not_ne_iff, ← Nat.card_coe_set_eq, Set.coe_ofPred] using
      Set.ncard_compl {i | hM.eigenvalues i ≠ 0}
  rw [nullity, nullity, rank_mul_eq_left_of_isUnit_det P _ hP,
    rank_mul_eq_right_of_isUnit_det Pᴴ A (by simpa [det_conjTranspose] using hP)]

end Matrix
