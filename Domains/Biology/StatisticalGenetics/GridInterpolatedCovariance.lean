/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Sym2
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Identifiability of grid-interpolated random-effect covariance

In a Bayesian mixed model for longitudinal traits, each subject `i` is measured at `m i` times,
and each time is interpolated linearly between the two neighbouring points of a common grid of
`k` points: the interpolation matrix `p i` has the barycentric weights of the measurement times
as rows. A random effect with a common `k × k` grid covariance `D` and a measurement noise
variance `s` give subject `i` the observed covariance `p i * D * (p i)ᵀ + s • 1`
(`observedCovariance`). The model is identifiable (`Identifiable`) when the observed covariances
of all subjects determine both `D` and `s` among positive semidefinite matrices and nonnegative
variances.

## Main results

* `covariance_identifiable_iff_rank_eq`: the block equation for the differences `D - D̂` and
  `s - ŝ` of two symmetric parameters is the homogeneous linear system of `designMatrix`, with
  `(∑ i, m i * (m i + 1)) / 2` equations and `k * (k + 1) / 2 + 1` unknowns, and the model is
  identifiable exactly when that matrix has full column rank.

## Implementation notes

The declarations keep the names they had as wanted statements. The proof is derived here. Each
diagonal block of `P (1 ⊗ (D - D̂)) Pᵀ + (s - ŝ) • 1` has the entries
`∑ u, ∑ v, p a u * (D - D̂) u v * p b v + (s - ŝ) [a = b]`, and the off-diagonal blocks vanish;
grouping the terms of `u` and `v` into unordered pairs, which the symmetry of `D - D̂` allows,
gives the rows of the design system. Full column rank is injectivity of the design matrix. If it
is injective, equal observed covariances force `D = D̂` and `s = ŝ`. Conversely, a nonzero
solution `(H, σ)` of the design system, with `H` symmetric, gives two different admissible
parameters with the same observed covariances: `c • 1 + H` and `c • 1`, which are positive
semidefinite for `c = ∑ u, ∑ v, |H u v|`, and the noise variances `max σ 0` and `max (-σ) 0`.
The result holds for every interpolation matrix; the hypotheses on the grid and the measurement
times are not used.

## References

* W. Chung and Y. Cho, "Bayesian mixed models for longitudinal genetic data: theory, concepts,
  and simulation studies", Genomics & Informatics 20(1) (2022), e8,
  https://doi.org/10.5808/gi.21080, Methods, "Model identifiability": Lemma 1 and Theorem 1, as
  stated in the main text; their proofs are in the article's Supplementary Data 1.
-/

@[expose] public section

namespace WantedExt.Biology.GridInterpolatedCovarianceWanted

open Matrix
open scoped Kronecker

/-- One equation per unordered pair of measurements within each subject. -/
abbrev EquationIndex {n : ℕ} (m : Fin n → ℕ) :=
  Σ i : Fin n, Sym2 (Fin (m i))

/-- Upper-triangular covariance coordinates, followed by the noise-variance coordinate. -/
abbrev ParameterIndex (k : ℕ) := Sym2 (Fin k) ⊕ Unit

/-- Barycentric weights at the two endpoints of the chosen grid interval. -/
noncomputable def interpolationRow {k : ℕ} (grid : Fin k → ℝ) (t : ℝ)
    (left right : Fin k) : Fin k → ℝ :=
  fun u => if u = left then (grid right - t) / (grid right - grid left)
    else if u = right then (t - grid left) / (grid right - grid left) else 0

/-- The block-diagonal interpolation matrix, with subject-grid pairs as columns. -/
noncomputable def blockInterpolation {n k : ℕ} {m : Fin n → ℕ}
    (p : ∀ i : Fin n, Matrix (Fin (m i)) (Fin k) ℝ) :
    Matrix (Σ i : Fin n, Fin (m i)) (Fin n × Fin k) ℝ :=
  (Matrix.blockDiagonal' p).submatrix id (fun iu => ⟨iu.1, iu.2⟩)

/-- Coefficients of each upper-triangular observed covariance entry. -/
noncomputable def designMatrix {n k : ℕ} {m : Fin n → ℕ}
    (p : ∀ i : Fin n, Matrix (Fin (m i)) (Fin k) ℝ) :
    Matrix (EquationIndex m) (ParameterIndex k) ℝ :=
  fun row col =>
    let ab := (Sym2.sortEquiv row.2).val
    match col with
    | .inl pair =>
      let uv := (Sym2.sortEquiv pair).val
      if uv.1 = uv.2 then p row.1 ab.1 uv.1 * p row.1 ab.2 uv.1
      else p row.1 ab.1 uv.1 * p row.1 ab.2 uv.2 +
        p row.1 ab.1 uv.2 * p row.1 ab.2 uv.1
    | .inr _ => if ab.1 = ab.2 then 1 else 0

/-- Upper-triangular entries of the covariance difference and the noise-variance difference. -/
noncomputable def parameterVector {k : ℕ} (H : Matrix (Fin k) (Fin k) ℝ) (s : ℝ) :
    ParameterIndex k → ℝ
  | .inl pair =>
    let uv := (Sym2.sortEquiv pair).val
    H uv.1 uv.2
  | .inr _ => s

/-- The observed covariance `p * D * pᵀ + s • 1` of one subject, for its `q × k` interpolation
matrix `p`, a common `k × k` grid covariance `D` and noise variance `s`, with `1` the `q × q`
identity matrix. -/
noncomputable def observedCovariance {q k : ℕ} (p : Matrix (Fin q) (Fin k) ℝ)
    (D : Matrix (Fin k) (Fin k) ℝ) (s : ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  p * D * p.transpose + s • 1

/-- Equality of all observed covariances determines both admissible covariance parameters. -/
def Identifiable {n k : ℕ} {m : Fin n → ℕ}
    (p : ∀ i : Fin n, Matrix (Fin (m i)) (Fin k) ℝ) : Prop :=
  ∀ (D Dhat : Matrix (Fin k) (Fin k) ℝ) (s shat : ℝ),
    D.PosSemidef → Dhat.PosSemidef → 0 ≤ s → 0 ≤ shat →
    (∀ i, observedCovariance (p i) D s = observedCovariance (p i) Dhat shat) →
    D = Dhat ∧ s = shat

variable {n k : ℕ} {m : Fin n → ℕ}

/-- The entries of the block interpolation matrix. -/
private theorem blockInterpolation_apply (p : ∀ i : Fin n, Matrix (Fin (m i)) (Fin k) ℝ)
    (i : Fin n) (a : Fin (m i)) (j : Fin n) (u : Fin k) :
    blockInterpolation p ⟨i, a⟩ (j, u) = if i = j then p i a u else 0 := by
  unfold blockInterpolation
  rw [submatrix_apply, blockDiagonal'_apply']
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

/-- The entries of `P (1 ⊗ H)`. -/
private theorem mul_kronecker_apply (p : ∀ i : Fin n, Matrix (Fin (m i)) (Fin k) ℝ)
    (H : Matrix (Fin k) (Fin k) ℝ) (i : Fin n) (a : Fin (m i)) (j : Fin n) (v : Fin k) :
    (blockInterpolation p * ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ H)) ⟨i, a⟩ (j, v) =
      if i = j then ∑ u, p i a u * H u v else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [blockInterpolation_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h
    simp [ite_mul]
  · simp [h, ite_mul]

/-- A diagonal block of `P (1 ⊗ H) Pᵀ`. -/
private theorem block_apply_same (p : ∀ i : Fin n, Matrix (Fin (m i)) (Fin k) ℝ)
    (H : Matrix (Fin k) (Fin k) ℝ) (i : Fin n) (a b : Fin (m i)) :
    (blockInterpolation p * ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ H) *
        (blockInterpolation p).transpose) ⟨i, a⟩ ⟨i, b⟩ =
      ∑ u, ∑ v, p i a u * H u v * p i b v := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [mul_kronecker_apply, Matrix.transpose_apply, blockInterpolation_apply]
  simp only [mul_ite, ite_mul, zero_mul, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- An off-diagonal block of `P (1 ⊗ H) Pᵀ` vanishes. -/
private theorem block_apply_ne (p : ∀ i : Fin n, Matrix (Fin (m i)) (Fin k) ℝ)
    (H : Matrix (Fin k) (Fin k) ℝ) {i i' : Fin n} (h : i ≠ i') (a : Fin (m i))
    (b : Fin (m i')) :
    (blockInterpolation p * ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ H) *
        (blockInterpolation p).transpose) ⟨i, a⟩ ⟨i', b⟩ = 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [mul_kronecker_apply, Matrix.transpose_apply, blockInterpolation_apply]
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun v _ => ?_
  by_cases hj : i = j
  · subst hj
    simp only [ite_true]
    rw [ite_eq_right (Ne.symm h), mul_zero]
  · simp [hj]

/-- The block equation holds exactly when each diagonal block vanishes. -/
private theorem blockEq_iff (p : ∀ i : Fin n, Matrix (Fin (m i)) (Fin k) ℝ)
    (H : Matrix (Fin k) (Fin k) ℝ) (s : ℝ) :
    blockInterpolation p * ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ H) *
        (blockInterpolation p).transpose + s • (1 : Matrix (Σ i : Fin n, Fin (m i)) _ ℝ) = 0 ↔
      ∀ i (a b : Fin (m i)),
        ∑ u, ∑ v, p i a u * H u v * p i b v + (if a = b then s else 0) = 0 := by
  constructor
  · intro h i a b
    have h' := congrFun (congrFun h ⟨i, a⟩) ⟨i, b⟩
    rw [Matrix.add_apply, block_apply_same, Matrix.smul_apply, Matrix.one_apply,
      Matrix.zero_apply] at h'
    by_cases hab : a = b
    · subst hab
      simpa using h'
    · have hne : (⟨i, a⟩ : Σ i : Fin n, Fin (m i)) ≠ ⟨i, b⟩ := fun h'' =>
        hab (eq_of_heq (Sigma.mk.inj h'').2)
      simpa [hab, hne] using h'
  · intro h
    ext ⟨i, a⟩ ⟨i', b⟩
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply]
    by_cases hi : i = i'
    · subst hi
      rw [block_apply_same]
      by_cases hab : a = b
      · subst hab
        simpa using h i a a
      · have hne : (⟨i, a⟩ : Σ i : Fin n, Fin (m i)) ≠ ⟨i, b⟩ := fun h'' =>
          hab (eq_of_heq (Sigma.mk.inj h'').2)
        simpa [hab, hne] using h i a b
    · have hne : (⟨i, a⟩ : Σ i : Fin n, Fin (m i)) ≠ ⟨i', b⟩ := fun h'' =>
        hi (congrArg Sigma.fst h'')
      rw [block_apply_ne p H hi, ite_eq_right hne]
      simp

/-- Summing over unordered pairs, with both orders on the off-diagonal pairs, is summing over
ordered pairs. -/
private theorem sum_sym2_sortEquiv (g : Fin k → Fin k → ℝ) :
    ∑ e : Sym2 (Fin k),
        (if (Sym2.sortEquiv e).val.1 = (Sym2.sortEquiv e).val.2 then
          g (Sym2.sortEquiv e).val.1 (Sym2.sortEquiv e).val.1
        else g (Sym2.sortEquiv e).val.1 (Sym2.sortEquiv e).val.2 +
          g (Sym2.sortEquiv e).val.2 (Sym2.sortEquiv e).val.1) =
      ∑ u, ∑ v, g u v := by
  let F : Fin k × Fin k → ℝ := fun x =>
    if x.1 = x.2 then g x.1 x.1 else g x.1 x.2 + g x.2 x.1
  change ∑ e : Sym2 (Fin k), F (Sym2.sortEquiv e).val = _
  rw [Equiv.sum_comp Sym2.sortEquiv (fun x => F x.val),
    ← Finset.sum_subtype (Finset.univ.filter fun x : Fin k × Fin k => x.1 ≤ x.2)
      (fun x => by simp) F,
    Finset.sum_filter, Fintype.sum_prod_type]
  calc ∑ u, ∑ v, (if u ≤ v then F (u, v) else 0)
      = ∑ u, ∑ v, ((if u ≤ v then g u v else 0) + (if u < v then g v u else 0)) := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        simp only [F]
        rcases lt_trichotomy u v with huv | rfl | hvu
        · simp [huv.le, huv, huv.ne]
        · simp
        · simp [not_le.2 hvu, not_lt.2 hvu.le]
    _ = ∑ u, ∑ v, (if u ≤ v then g u v else 0) + ∑ u, ∑ v, (if u < v then g v u else 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_add_distrib
    _ = ∑ u, ∑ v, (if u ≤ v then g u v else 0) + ∑ u, ∑ v, (if v < u then g u v else 0) := by
        rw [Finset.sum_comm (f := fun u v => if u < v then g v u else 0)]
    _ = ∑ u, ∑ v, g u v := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        rcases le_or_gt u v with huv | hvu
        · simp [huv, not_lt.2 huv]
        · simp [not_le.2 hvu, hvu]

/-- The sorted pair of `s(a, b)` when `a ≤ b`. -/
private theorem sortEquiv_mk_of_le {a b : Fin k} (hab : a ≤ b) :
    (Sym2.sortEquiv s(a, b)).val = (a, b) := by
  simp [Sym2.sortEquiv, hab]

/-- The sorted pair of `s(a, b)` when `b ≤ a`. -/
private theorem sortEquiv_mk_of_ge {a b : Fin k} (hba : b ≤ a) :
    (Sym2.sortEquiv s(a, b)).val = (b, a) := by
  simp [Sym2.sortEquiv, hba]

/-- An entry of the design system. -/
private theorem design_mulVec_apply (p : ∀ i : Fin n, Matrix (Fin (m i)) (Fin k) ℝ)
    (H : Matrix (Fin k) (Fin k) ℝ) (hH : H.IsSymm) (s : ℝ) (i : Fin n)
    (e : Sym2 (Fin (m i))) :
    (designMatrix p *ᵥ parameterVector H s) ⟨i, e⟩ =
      ∑ u, ∑ v, p i (Sym2.sortEquiv e).val.1 u * H u v * p i (Sym2.sortEquiv e).val.2 v +
        (if (Sym2.sortEquiv e).val.1 = (Sym2.sortEquiv e).val.2 then s else 0) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  congr 1
  · rw [← sum_sym2_sortEquiv]
    refine Finset.sum_congr rfl fun pair _ => ?_
    simp only [designMatrix, parameterVector]
    split_ifs with huv
    · rw [← huv]
      ring
    · rw [hH.apply]
      ring
  · simp only [designMatrix, parameterVector, Finset.univ_unique, Finset.sum_singleton]
    split_ifs <;> simp

/-- The quadratic form of a symmetric matrix is symmetric in the two rows. -/
private theorem sum_swap_of_isSymm {q : ℕ} (P : Matrix (Fin q) (Fin k) ℝ)
    (H : Matrix (Fin k) (Fin k) ℝ) (hH : H.IsSymm) (a b : Fin q) :
    ∑ u, ∑ v, P b u * H u v * P a v = ∑ u, ∑ v, P a u * H u v * P b v := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [hH.apply]
  ring

/-- The design system holds exactly when each diagonal block vanishes. -/
private theorem design_eq_zero_iff (p : ∀ i : Fin n, Matrix (Fin (m i)) (Fin k) ℝ)
    (H : Matrix (Fin k) (Fin k) ℝ) (hH : H.IsSymm) (s : ℝ) :
    designMatrix p *ᵥ parameterVector H s = 0 ↔
      ∀ i (a b : Fin (m i)),
        ∑ u, ∑ v, p i a u * H u v * p i b v + (if a = b then s else 0) = 0 := by
  constructor
  · intro h i a b
    have h' := congrFun h ⟨i, s(a, b)⟩
    rw [design_mulVec_apply p H hH, Pi.zero_apply] at h'
    rcases le_total a b with hab | hba
    · rwa [sortEquiv_mk_of_le hab] at h'
    · rw [sortEquiv_mk_of_ge hba, sum_swap_of_isSymm (p i) H hH] at h'
      simpa [eq_comm] using h'
  · intro h
    funext ⟨i, e⟩
    rw [design_mulVec_apply p H hH, Pi.zero_apply]
    exact h i _ _

/-- An entry of an observed covariance. -/
private theorem observedCovariance_apply {q : ℕ} (P : Matrix (Fin q) (Fin k) ℝ)
    (D : Matrix (Fin k) (Fin k) ℝ) (s : ℝ) (a b : Fin q) :
    observedCovariance P D s a b =
      ∑ u, ∑ v, P a u * D u v * P b v + (if a = b then s else 0) := by
  simp only [observedCovariance, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  split_ifs <;> simp

/-- Two observed covariances agree exactly when the difference equations hold. -/
private theorem observed_eq_iff {q : ℕ} (P : Matrix (Fin q) (Fin k) ℝ)
    (D Dhat : Matrix (Fin k) (Fin k) ℝ) (s shat : ℝ) :
    observedCovariance P D s = observedCovariance P Dhat shat ↔
      ∀ a b, ∑ u, ∑ v, P a u * (D - Dhat) u v * P b v +
        (if a = b then s - shat else 0) = 0 := by
  have key : ∀ a b, observedCovariance P D s a b - observedCovariance P Dhat shat a b =
      ∑ u, ∑ v, P a u * (D - Dhat) u v * P b v + (if a = b then s - shat else 0) := by
    intro a b
    rw [observedCovariance_apply, observedCovariance_apply]
    simp only [Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
    split_ifs <;> ring
  constructor
  · intro h a b
    rw [← key, h, sub_self]
  · intro h
    ext a b
    rw [← sub_eq_zero, key]
    exact h a b

/-- A large multiple of the identity plus a symmetric matrix is positive semidefinite. -/
private theorem posSemidef_smul_one_add (H : Matrix (Fin k) (Fin k) ℝ) (hH : H.IsSymm) :
    ((∑ u, ∑ v, |H u v|) • (1 : Matrix (Fin k) (Fin k) ℝ) + H).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · rw [isHermitian_iff_isSymm]
    exact (isSymm_one.smul _).add hH
  · have hS : ∀ w, x w ^ 2 ≤ ∑ w', x w' ^ 2 := fun w =>
      Finset.single_le_sum (fun w' _ => sq_nonneg (x w')) (Finset.mem_univ w)
    have hterm : ∀ u v, -(x u * (H u v * x v)) ≤ |H u v| * ∑ w, x w ^ 2 := by
      intro u v
      have h1 : |x u * x v| ≤ ∑ w, x w ^ 2 := by
        rw [abs_mul]
        nlinarith [hS u, hS v, abs_nonneg (x u), abs_nonneg (x v), sq_abs (x u), sq_abs (x v),
          two_mul_le_add_sq |x u| |x v|]
      calc -(x u * (H u v * x v)) ≤ |x u * (H u v * x v)| := neg_le_abs _
        _ = |H u v| * |x u * x v| := by
          rw [abs_mul, abs_mul, abs_mul]
          ring
        _ ≤ |H u v| * ∑ w, x w ^ 2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have hsum : -(∑ u, ∑ v, x u * (H u v * x v)) ≤
        (∑ u, ∑ v, |H u v|) * ∑ w, x w ^ 2 := by
      rw [← Finset.sum_neg_distrib, Finset.sum_mul]
      refine Finset.sum_le_sum fun u _ => ?_
      rw [← Finset.sum_neg_distrib, Finset.sum_mul]
      exact Finset.sum_le_sum fun v _ => hterm u v
    rw [star_trivial, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
    have hxx : x ⬝ᵥ x = ∑ w, x w ^ 2 := by simp [dotProduct, sq]
    have hxH : x ⬝ᵥ (H *ᵥ x) = ∑ u, ∑ v, x u * (H u v * x v) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [hxx, hxH]
    linarith

/-- A matrix has full column rank exactly when its `mulVec` is injective. -/
private theorem rank_eq_card_iff {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℝ) :
    A.rank = Fintype.card κ ↔ Function.Injective A.mulVec := by
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at h
  rw [Matrix.rank]
  constructor
  · intro hr
    have hk : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 0 := by omega
    rw [Submodule.finrank_eq_zero] at hk
    rw [← Matrix.coe_mulVecLin]
    exact LinearMap.ker_eq_bot.mp hk
  · intro hinj
    have hk : LinearMap.ker A.mulVecLin = ⊥ :=
      LinearMap.ker_eq_bot.mpr (by rwa [Matrix.coe_mulVecLin])
    rw [hk, finrank_bot] at h
    omega

-- The statement keeps the hypotheses `hgrid`, `hadjacent` and `htime` of the wanted statement;
-- the proof does not use them, as the result holds for every interpolation matrix.
set_option linter.unusedVariables false in
/-- For arbitrary measurement times in adjacent intervals of a strictly increasing grid,
the block covariance-difference equation is equivalent to the homogeneous system whose
coefficients are `designMatrix` and whose unknowns are `parameterVector`. There are
`(∑ i, m i * (m i + 1)) / 2` equations and `k * (k + 1) / 2 + 1` unknowns.
The common grid covariance and noise variance are identifiable exactly when this matrix
has full column rank. Covariance parameters range over positive semidefinite real matrices
and nonnegative variances, including degenerate Gaussian covariances; the algebraic
equivalence needs only symmetry of the two matrices. Subjects may have different numbers
of measurements, and endpoints of grid intervals are allowed.

Source: W. Chung and Y. Cho, "Bayesian mixed models for longitudinal genetic data:
theory, concepts, and simulation studies", Genomics & Informatics 20(1) (2022), e8,
Equations (1)–(2), Lemma 1 and Theorem 1, https://doi.org/10.5808/gi.21080. -/
theorem covariance_identifiable_iff_rank_eq (n k : ℕ) (m : Fin n → ℕ)
    (grid : Fin k → ℝ) (time : ∀ i : Fin n, Fin (m i) → ℝ)
    (left right : ∀ i : Fin n, Fin (m i) → Fin k)
    (hgrid : StrictMono grid)
    (hadjacent : ∀ i a, (right i a).val = (left i a).val + 1)
    (htime : ∀ i a, grid (left i a) ≤ time i a ∧ time i a ≤ grid (right i a)) :
    let p : ∀ i : Fin n, Matrix (Fin (m i)) (Fin k) ℝ :=
      fun i a => interpolationRow grid (time i a) (left i a) (right i a)
    let A := designMatrix p
    let P := blockInterpolation p
    Fintype.card (Σ i : Fin n, Fin (m i)) = ∑ i, m i ∧
    Fintype.card (EquationIndex m) = (∑ i, m i * (m i + 1)) / 2 ∧
    Fintype.card (ParameterIndex k) = k * (k + 1) / 2 + 1 ∧
    (∀ (D Dhat : Matrix (Fin k) (Fin k) ℝ) (s shat : ℝ),
      D.IsSymm → Dhat.IsSymm →
      (P * ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ (D - Dhat)) * P.transpose +
          (s - shat) • 1 = 0 ↔
        A *ᵥ parameterVector (D - Dhat) (s - shat) = 0)) ∧
    (Identifiable p ↔ A.rank = k * (k + 1) / 2 + 1) := by
  intro p A P
  have hcardP : Fintype.card (ParameterIndex k) = k * (k + 1) / 2 + 1 := by
    rw [Fintype.card_sum, Sym2.card, Fintype.card_fin, Fintype.card_unit, Nat.choose_two_right,
      Nat.add_sub_cancel, Nat.mul_comm]
  have hequiv : ∀ (D Dhat : Matrix (Fin k) (Fin k) ℝ) (s shat : ℝ), D.IsSymm → Dhat.IsSymm →
      (P * ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ (D - Dhat)) * P.transpose +
          (s - shat) • 1 = 0 ↔
        A *ᵥ parameterVector (D - Dhat) (s - shat) = 0) := fun D Dhat s shat hD hDhat =>
    (blockEq_iff p (D - Dhat) (s - shat)).trans
      (design_eq_zero_iff p (D - Dhat) (hD.sub hDhat) (s - shat)).symm
  refine ⟨by simp [Fintype.card_sigma], ?_, hcardP, hequiv, ?_⟩
  · rw [Fintype.card_sigma]
    simp only [Sym2.card, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel]
    have h2 : ∑ i, m i * (m i + 1) = 2 * ∑ i, m i * (m i + 1) / 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ =>
        (Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self (m i))).symm
    rw [h2, Nat.mul_div_cancel_left _ two_pos]
    exact Finset.sum_congr rfl fun i _ => by rw [Nat.mul_comm]
  · rw [← hcardP, rank_eq_card_iff]
    constructor
    · intro hId θ₁ θ₂ hθ
      set θ := θ₁ - θ₂ with hθdef
      have hAθ : A *ᵥ θ = 0 := by rw [hθdef, Matrix.mulVec_sub, hθ, sub_self]
      set H : Matrix (Fin k) (Fin k) ℝ := fun u v => θ (Sum.inl s(u, v)) with hHdef
      have hH : H.IsSymm := by
        ext u v
        change θ (Sum.inl s(v, u)) = θ (Sum.inl s(u, v))
        rw [Sym2.eq_swap]
      set σ := θ (Sum.inr ()) with hσ
      have hθH : parameterVector H σ = θ := by
        funext x
        rcases x with pair | ⟨⟩
        · simp only [parameterVector, H]
          congr 2
          exact Sym2.sortEquiv.symm_apply_apply pair
        · rfl
      set c := ∑ u, ∑ v, |H u v| with hc
      have hc0 : 0 ≤ c := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hsub : c • (1 : Matrix (Fin k) (Fin k) ℝ) + H - c • 1 = H := add_sub_cancel_left _ _
      have hσsub : max σ 0 - max (-σ) 0 = σ := by
        rcases le_total σ 0 with h | h
        · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]
          ring
        · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]
          ring
      have hobs : ∀ i, observedCovariance (p i) (c • 1 + H) (max σ 0) =
          observedCovariance (p i) (c • 1) (max (-σ) 0) := by
        intro i
        rw [observed_eq_iff, hsub, hσsub]
        rw [← hθH, design_eq_zero_iff p H hH] at hAθ
        exact hAθ i
      obtain ⟨hDeq, hseq⟩ := hId (c • 1 + H) (c • 1) (max σ 0) (max (-σ) 0)
        (posSemidef_smul_one_add H hH) (PosSemidef.one.smul hc0) (le_max_right _ _)
        (le_max_right _ _) hobs
      have hH0 : H = 0 := by rw [← hsub, hDeq, sub_self]
      have hσ0 : σ = 0 := by rw [← hσsub, hseq, sub_self]
      have hθ0 : θ = 0 := by
        rw [← hθH, hH0, hσ0]
        funext x
        rcases x with pair | ⟨⟩ <;> rfl
      exact sub_eq_zero.mp hθ0
    · intro hinj D Dhat s shat hD hDhat _ _ hobs
      have hsymm : (D - Dhat).IsSymm := hD.1.isSymm.sub hDhat.1.isSymm
      have h0 : A *ᵥ parameterVector (D - Dhat) (s - shat) = A *ᵥ 0 := by
        rw [Matrix.mulVec_zero]
        exact (design_eq_zero_iff p (D - Dhat) hsymm (s - shat)).2 fun i =>
          (observed_eq_iff (p i) D Dhat s shat).1 (hobs i)
      have hθ0 := hinj h0
      refine ⟨?_, ?_⟩
      · rw [← sub_eq_zero]
        ext u v
        rcases le_total u v with huv | hvu
        · have h' := congrFun hθ0 (Sum.inl s(u, v))
          simpa [parameterVector, sortEquiv_mk_of_le huv] using h'
        · have h' := congrFun hθ0 (Sum.inl s(u, v))
          simp only [parameterVector, sortEquiv_mk_of_ge hvu, Pi.zero_apply] at h'
          rw [Matrix.zero_apply, ← hsymm.apply]
          exact h'
      · have h' := congrFun hθ0 (Sum.inr ())
        simp only [parameterVector, Pi.zero_apply] at h'
        exact sub_eq_zero.mp h'

end WantedExt.Biology.GridInterpolatedCovarianceWanted
