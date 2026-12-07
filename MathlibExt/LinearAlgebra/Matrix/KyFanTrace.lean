/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Matrix.Hermitian

import Mathlib.Algebra.Order.Star.Real

/-!
# Ky Fan's trace maximum principle

For a real symmetric `p × p` matrix `Q` and `d ≤ p`, the maximum of `tr(Uᵀ Q U)` over real
`p × d` frames with `Uᵀ U = I_d` is the sum of the `d` largest eigenvalues. A frame of leading
eigenvectors attains the maximum. A strict gap at the cutoff makes its column space unique.
All eigenvalue indices below start at zero; repeated eigenvalues are counted with multiplicity.

* Ky Fan, *On a theorem of Weyl concerning eigenvalues of linear transformations. I*,
  Proc. Natl. Acad. Sci. USA **35** (1949), 652–655, doi:10.1073/pnas.35.11.652.
-/

@[expose] public section

namespace Matrix.IsHermitian

variable {p d : ℕ} {Q : Matrix (Fin p) (Fin p) ℝ}

local notation:max "spec " h:arg => LinearMap.IsSymmetric.eigenvalues
  (isSymmetric_toEuclideanLin_iff.mpr h) finrank_euclideanSpace_fin
local notation:max "axes " h:arg => LinearMap.IsSymmetric.eigenvectorBasis
  (isSymmetric_toEuclideanLin_iff.mpr h) finrank_euclideanSpace_fin

/-- For a real symmetric `p × p` matrix `Q` and `d ≤ p`, the `p × d` matrix `V` with
`Vᵢⱼ = (vⱼ)ᵢ`, where `v₀, …, vₚ₋₁` are orthonormal eigenvectors of `Q` ordered by
nonincreasing eigenvalue (with multiplicity). -/
noncomputable def leadingFrame (hQ : Q.IsHermitian) (hd : d ≤ p) : Matrix (Fin p) (Fin d) ℝ :=
  of fun i j ↦ (axes hQ (j.castLE hd)) i

private theorem fullFrame_mem (hQ : Q.IsHermitian) :
    leadingFrame hQ (le_refl p) ∈ unitaryGroup (Fin p) ℝ :=
  (EuclideanSpace.basisFun (Fin p) ℝ).toMatrix_orthonormalBasis_mem_unitary (axes hQ)

/-- For real symmetric `Q` of size `p` and `d ≤ p`, its leading frame `V` satisfies
`Vᵀ V = I_d`, including when `d = 0`. -/
theorem leadingFrame_orthonormal (hQ : Q.IsHermitian) (hd : d ≤ p) :
    (leadingFrame hQ hd)ᵀ * leadingFrame hQ hd = 1 := by
  have full := mem_unitaryGroup_iff'.mp (fullFrame_mem hQ)
  change (leadingFrame hQ (le_refl p))ᴴ * _ = _ at full
  rw [conjTranspose_eq_transpose_of_trivial] at full
  rw [← submatrix_one (Fin.castLE hd) (Fin.castLE_injective hd), ← full,
    submatrix_mul _ _ _ id _ Function.bijective_id]
  rfl

/-- For real symmetric `Q` of size `p` and `d ≤ p`, its leading frame `V` satisfies
`Q V = V diag(λ₀, …, λ_{d-1})`, with the eigenvalues in nonincreasing order. -/
theorem mul_leadingFrame (hQ : Q.IsHermitian) (hd : d ≤ p) :
    Q * leadingFrame hQ hd = leadingFrame hQ hd * diagonal (fun j ↦ spec hQ (j.castLE hd)) := by
  ext i j
  have hj := (isSymmetric_toEuclideanLin_iff.mpr hQ).apply_eigenvectorBasis
    finrank_euclideanSpace_fin (j.castLE hd)
  have hij := congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v i) hj
  rw [mul_diagonal, mul_comm]
  exact hij

/-- For real symmetric `Q` of size `p` and `d ≤ p`, its leading frame `V` satisfies
`tr(Vᵀ Q V) = ∑_{j < d} λⱼ`, with the eigenvalues in nonincreasing order. -/
theorem trace_leadingFrame (hQ : Q.IsHermitian) (hd : d ≤ p) :
    ((leadingFrame hQ hd)ᵀ * Q * leadingFrame hQ hd).trace =
      ∑ j : Fin d, spec hQ (j.castLE hd) := by
  rw [Matrix.mul_assoc, mul_leadingFrame, ← Matrix.mul_assoc, leadingFrame_orthonormal,
    one_mul, trace_diagonal]

-- In eigenbasis coordinates, the compression is diagonal-weighted. The row masses are
-- diagonal entries of an orthogonal projection: each is in [0,1] and their sum is d.
private theorem fullFrame_mul_transpose (hQ : Q.IsHermitian) :
    leadingFrame hQ (le_refl p) * (leadingFrame hQ (le_refl p))ᵀ = 1 := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    mem_unitaryGroup_iff.mp (fullFrame_mem hQ)

private theorem trace_in_frame (hQ : Q.IsHermitian) (U : Matrix (Fin p) (Fin d) ℝ) :
    let W := (leadingFrame hQ (le_refl p))ᵀ * U
    (Uᵀ * Q * U).trace = ∑ i, spec hQ i * (W * Wᵀ) i i := by
  let V := leadingFrame hQ (le_refl p)
  let W := Vᵀ * U
  have hu : V * W = U := by
    rw [← Matrix.mul_assoc, fullFrame_mul_transpose, Matrix.one_mul]
  have hq : Vᵀ * Q * V = diagonal (spec hQ) := by
    rw [Matrix.mul_assoc, mul_leadingFrame, ← Matrix.mul_assoc, leadingFrame_orthonormal,
      Matrix.one_mul]
    rfl
  change _ = ∑ i, spec hQ i * (W * Wᵀ) i i
  calc _ = (Wᵀ * (Vᵀ * Q * V) * W).trace := by
            conv_lhs => rw [← hu, transpose_mul]
            simp only [Matrix.mul_assoc]
       _ = _ := by
            rw [hq, trace_mul_cycle]
            simp [trace, diag, mul_diagonal, mul_comm]

private theorem row_mass_bounds (W : Matrix (Fin p) (Fin d) ℝ) (h : Wᵀ * W = 1) (i : Fin p) :
    0 ≤ (W * Wᵀ) i i ∧ (W * Wᵀ) i i ≤ 1 := by
  let P := W * Wᵀ
  have ht : Pᵀ = P := by simp [P]
  have hp : P * P = P := by
    simp only [P, Matrix.mul_assoc, ← Matrix.mul_assoc Wᵀ W Wᵀ, h, Matrix.one_mul]
  have hh := (posSemidef_self_mul_conjTranspose W).diag_nonneg (i := i)
  have hc := (posSemidef_self_mul_conjTranspose (1 - P)).diag_nonneg (i := i)
  simp only [conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_one, ht,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hp, sub_self, sub_zero] at hc
  exact ⟨by simpa only [conjTranspose_eq_transpose_of_trivial] using hh,
    sub_nonneg.mp (by simpa [sub_apply] using hc)⟩

private theorem sum_row_mass (W : Matrix (Fin p) (Fin d) ℝ) (h : Wᵀ * W = 1) :
    ∑ i, (W * Wᵀ) i i = (d : ℝ) := by
  change (W * Wᵀ).trace = _
  rw [trace_mul_comm, h, trace_one]
  simp

-- Extend a sum over the first d indices by zero, without choosing an inhabitant of Fin d.
private theorem prefix_sum {M : Type*} [AddCommMonoid M] (hd : d ≤ p) (f : Fin p → M) :
    (∑ i : Fin p, if i.val < d then f i else 0) = ∑ j : Fin d, f (j.castLE hd) := by
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun (j : Fin d) _ ↦ j.castLE hd)
  · exact fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
  · exact fun _ _ _ _ h ↦ Fin.castLE_injective hd h
  · exact fun i hi ↦ ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩
  · exact fun _ _ ↦ rfl

private theorem shifted_mass_le (s w : Fin p → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (c : ℝ) (hc₁ : ∀ i : Fin p, i.val < d → c ≤ s i) (hc₂ : ∀ i : Fin p, d ≤ i.val → s i ≤ c)
    (i : Fin p) :
    (s i - c) * w i ≤ (if i.val < d then s i - c else 0) := by
  split_ifs with hi
  · exact mul_le_of_le_one_right (sub_nonneg.mpr (hc₁ i hi)) (hw i).2
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hc₂ i (not_lt.mp hi))) (hw i).1

private theorem shifted_mass_sum (s w : Fin p → ℝ) (hd : d ≤ p) (hsum : ∑ i, w i = d) (c : ℝ) :
    (∑ i : Fin p, ((if i.val < d then s i - c else 0) - (s i - c) * w i)) =
      (∑ j : Fin d, s (j.castLE hd)) - ∑ i, s i * w i := by
  simp only [Finset.sum_sub_distrib, prefix_sum hd, sub_mul, ← Finset.mul_sum, hsum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem eigenCoords_orthonormal (hQ : Q.IsHermitian) {U : Matrix (Fin p) (Fin d) ℝ}
    (hU : Uᵀ * U = 1) :
    let W := (leadingFrame hQ (le_refl p))ᵀ * U
    Wᵀ * W = 1 := by
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (leadingFrame hQ (le_refl p)), fullFrame_mul_transpose, Matrix.one_mul, hU]

/-- **Ky Fan maximum principle (upper bound).** For real symmetric `Q` of size `p`,
`d ≤ p`, and a real `p × d` matrix `U` with `Uᵀ U = I_d`, `tr(Uᵀ Q U) ≤ ∑_{j < d} λⱼ`,
where the eigenvalues are in nonincreasing order, counted with multiplicity. -/
theorem trace_le_sum_eigenvalues (hQ : Q.IsHermitian) (hd : d ≤ p) {U : Matrix (Fin p) (Fin d) ℝ}
    (hU : Uᵀ * U = 1) : (Uᵀ * Q * U).trace ≤ ∑ j : Fin d, spec hQ (j.castLE hd) := by
  let W := (leadingFrame hQ (le_refl p))ᵀ * U
  let w := fun i ↦ (W * Wᵀ) i i
  have hW : Wᵀ * W = 1 := eigenCoords_orthonormal hQ hU
  rw [trace_in_frame hQ U]
  change (∑ i, spec hQ i * w i) ≤ _
  obtain rfl | hp := Nat.eq_zero_or_pos p
  · have : d = 0 := by omega
    subst d
    simp
  let k : Fin p := ⟨min d (p - 1), by omega⟩
  have hs := (isSymmetric_toEuclideanLin_iff.mpr hQ).eigenvalues_antitone finrank_euclideanSpace_fin
  have h := shifted_mass_le (spec hQ) w (row_mass_bounds W hW) (spec hQ k) (d := d)
    (fun i hi ↦ hs (show i ≤ k from (by change i.val ≤ min d (p - 1); omega)))
    (fun i hi ↦ hs (show k ≤ i from (by change min d (p - 1) ≤ i.val; omega)))
  have hn := Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ sub_nonneg.mpr (h i))
  rwa [shifted_mass_sum _ _ hd (sum_row_mass W hW), sub_nonneg] at hn

/-- For real symmetric `Q` of size `p` and `d ≤ p`, the greatest value of `tr(Uᵀ Q U)`
over real `p × d` frames satisfying `Uᵀ U = I_d` is `∑_{j < d} λⱼ`, the sum of the `d`
largest eigenvalues counted with multiplicity. -/
theorem isGreatest_trace (hQ : Q.IsHermitian) (hd : d ≤ p) :
    IsGreatest {z : ℝ | ∃ U : Matrix (Fin p) (Fin d) ℝ, Uᵀ * U = 1 ∧ (Uᵀ * Q * U).trace = z}
      (∑ j : Fin d, spec hQ (j.castLE hd)) := by
  refine ⟨⟨hQ.leadingFrame hd, hQ.leadingFrame_orthonormal hd, hQ.trace_leadingFrame hd⟩, ?_⟩
  rintro _ ⟨U, hU, rfl⟩
  exact hQ.trace_le_sum_eigenvalues hd hU

private theorem tail_zero_of_optimal (s w : Fin p → ℝ) (hs : Antitone s) (hd₀ : 0 < d)
    (hdp : d < p) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hsum : ∑ i, w i = d)
    (hgap : s ⟨d, hdp⟩ < s ⟨d - 1, by omega⟩)
    (heq : ∑ i, s i * w i = ∑ j : Fin d, s (j.castLE hdp.le)) :
    ∀ i : Fin p, d ≤ i.val → w i = 0 := by
  let k : Fin p := ⟨d - 1, by omega⟩
  have hi₁ (i : Fin p) (hi : i.val < d) : s k ≤ s i := hs (by change i.val ≤ d - 1; omega)
  have hi₂ (i : Fin p) (hi : d ≤ i.val) : s i < s k := (hs (show (⟨d, hdp⟩ : Fin p) ≤ i
    from hi)).trans_lt hgap
  have hn := shifted_mass_le s w hw (s k) hi₁ (fun i hi ↦ (hi₂ i hi).le)
  have hz := shifted_mass_sum s w hdp.le hsum (s k)
  rw [heq, sub_self] at hz
  intro i hi
  have hz' := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sub_nonneg.mpr (hn j))).mp hz i
    (Finset.mem_univ _)
  rw [ite_eq_right (not_lt.mpr hi), zero_sub, neg_eq_zero, mul_eq_zero] at hz'
  exact hz'.resolve_left (sub_ne_zero.mpr (hi₂ i hi).ne)

/-- For real symmetric `Q` of size `p`, suppose `0 < d < p` and `λ_{d-1} > λ_d`
in zero-based nonincreasing order. If a real `p × d` frame `U` satisfies `Uᵀ U = I_d` and
`tr(Uᵀ Q U) = ∑_{j < d} λⱼ`, then `U = V R` for the leading frame `V` and some orthogonal
`d × d` matrix `R`. Thus the subspace, not its ordered basis, is unique. -/
theorem eq_leadingFrame_mul_of_gap (hQ : Q.IsHermitian) (hd₀ : 0 < d) (hdp : d < p)
    (hgap : spec hQ ⟨d, hdp⟩ < spec hQ ⟨d - 1, by omega⟩) {U : Matrix (Fin p) (Fin d) ℝ}
    (hU : Uᵀ * U = 1) (heq : (Uᵀ * Q * U).trace = ∑ j : Fin d, spec hQ (j.castLE hdp.le)) :
    ∃ R : orthogonalGroup (Fin d) ℝ, U = leadingFrame hQ hdp.le * R.val := by
  let V := leadingFrame hQ (le_refl p)
  let W := Vᵀ * U
  have hW : Wᵀ * W = 1 := eigenCoords_orthonormal hQ hU
  have hVW : V * W = U := by
    rw [← Matrix.mul_assoc, fullFrame_mul_transpose, Matrix.one_mul]
  rw [trace_in_frame hQ] at heq
  have hz := tail_zero_of_optimal (spec hQ) (fun i ↦ (W * Wᵀ) i i)
    ((isSymmetric_toEuclideanLin_iff.mpr hQ).eigenvalues_antitone _) hd₀ hdp
    (row_mass_bounds W hW) (sum_row_mass W hW) hgap heq
  have hzero (i : Fin p) (hi : d ≤ i.val) (j : Fin d) : W i j = 0 := by
    have h := hz i hi
    simp only [Matrix.mul_apply, transpose_apply, ← sq] at h
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ ↦ sq_nonneg (W i a))).mp h j (Finset.mem_univ _))
  let R := W.submatrix (Fin.castLE hdp.le) id
  have hUR : U = leadingFrame hQ hdp.le * R := by
    rw [← hVW]
    ext i j
    change ∑ k, V i k * W k j = ∑ k : Fin d, V i (k.castLE hdp.le) * W (k.castLE hdp.le) j
    rw [← prefix_sum hdp.le (fun k ↦ V i k * W k j)]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs with hk
    · rfl
    · rw [hzero k (not_lt.mp hk), mul_zero]
  refine ⟨⟨R, (mem_orthogonalGroup_iff' _ _).mpr ?_⟩, hUR⟩
  rw [hUR, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (leadingFrame hQ hdp.le)ᵀ,
    leadingFrame_orthonormal, Matrix.one_mul] at hU
  exact hU

end Matrix.IsHermitian
