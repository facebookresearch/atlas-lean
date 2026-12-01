/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Exponential stability of linear difference equations

For a real or complex square matrix, strict spectral stability is equivalent to a geometric
bound on its powers, and to convergence to zero of the trajectory from every initial vector.
The bound is available at every positive rate above the spectral radius. We use the maximum
absolute row-sum norm and the corresponding sup norm on vectors. Changing to an equivalent
matrix norm changes the prefactor, not the rate.

We use the Gelfand radius for the quantitative bound, rather than expanding a Jordan form.
Conversely, convergence on every initial vector gives entrywise convergence of the powers by
using the standard basis vectors. Some positive power then has norm below one. For a real
matrix, entrywise complexification preserves all the power norms used here.

## References

* E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
  2nd ed., Springer, 1998, Proposition C.5.1(2) and Definition C.5.2, pp. 491–492.
  <https://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf>
-/

@[expose] public section

open Filter Set
open scoped ENNReal Matrix.Norms.Operator Topology

namespace MathlibExt.Analysis.ODE.LinearDifferenceStability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section NormedField

variable {𝕜 : Type*} [NormedField 𝕜]

/-- The powers of `A` are bounded in the maximum absolute row-sum norm by `C r^k`,
for a positive prefactor `C` and a rate `0 ≤ r < 1`, uniformly over `k ≥ 0`. -/
def HasGeometricPowerBound (A : Matrix ι ι 𝕜) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ r ∈ Ico (0 : ℝ) 1, ∀ k : ℕ, ‖A ^ k‖ ≤ C * r ^ k

/-- **Solution of the linear recurrence.** If `x(k+1) = A x(k)` for every natural `k`,
then `x(k) = A^k x(0)` for every natural `k`. -/
theorem trajectory_eq_pow_mulVec (A : Matrix ι ι 𝕜) {x : ℕ → ι → 𝕜}
    (h : ∀ k, x (k + 1) = A.mulVec (x k)) (k : ℕ) : x k = (A ^ k).mulVec (x 0) := by
  induction k with
  | zero => simp
  | succ k ih => rw [h k, ih, pow_succ', Matrix.mulVec_mulVec]

/-- A geometric bound in the row-sum norm exists exactly when the Gelfand radius is below one. -/
theorem hasGeometricPowerBound_iff_gelfandRadius_lt_one (A : Matrix ι ι 𝕜) :
    HasGeometricPowerBound A ↔ gelfandRadius A < 1 := by
  constructor
  · rintro ⟨C, _, r, hr, H⟩
    exact (gelfandRadius_le_of_bound hr.1 H).trans_lt hr.2
  · intro h
    obtain ⟨r, hρ, hr⟩ := exists_between h
    obtain ⟨C, hC, hbound⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt A hρ
    exact ⟨C, hC, r, ⟨(gelfandRadius_nonneg A).trans hρ.le, hr⟩, hbound⟩

/-- Geometrically bounded matrix powers send every initial vector to zero in the limit. -/
theorem tendsto_pow_mulVec_of_hasGeometricPowerBound (A : Matrix ι ι 𝕜)
    (h : HasGeometricPowerBound A) (v : ι → 𝕜) :
    Tendsto (fun k : ℕ => (A ^ k).mulVec v) atTop (𝓝 0) := by
  obtain ⟨C, _, r, hr, hpow⟩ := h
  have hlim : Tendsto (fun k : ℕ => (C * r ^ k) * ‖v‖) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.1 hr.2).const_mul C).mul_const ‖v‖
  refine squeeze_zero_norm (fun k => ?_) hlim
  exact (Matrix.linfty_opNorm_mulVec (A ^ k) v).trans
    (mul_le_mul_of_nonneg_right (hpow k) (norm_nonneg v))

private theorem tendsto_powers_of_forall_mulVec (A : Matrix ι ι 𝕜)
    (h : ∀ v : ι → 𝕜, Tendsto (fun k : ℕ => (A ^ k).mulVec v) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => A ^ k) atTop (𝓝 0) := by
  change Tendsto (fun k : ℕ => fun i j => (A ^ k) i j) atTop (𝓝 (fun _ _ => 0))
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply] using
    (tendsto_pi_nhds.mp (h (Pi.single j 1))) i

/-- **Geometric bounds and pointwise decay.** The powers of `A` admit a geometric bound
in the maximum absolute row-sum norm exactly when `A^k v` tends to zero for every initial
vector `v`. For the converse, convergence on the standard basis suffices. -/
theorem hasGeometricPowerBound_iff_tendsto_pow_mulVec (A : Matrix ι ι 𝕜) :
    HasGeometricPowerBound A ↔
      ∀ v : ι → 𝕜, Tendsto (fun k : ℕ => (A ^ k).mulVec v) atTop (𝓝 0) := by
  refine ⟨tendsto_pow_mulVec_of_hasGeometricPowerBound A, fun h => ?_⟩
  rw [hasGeometricPowerBound_iff_gelfandRadius_lt_one]
  have hp : Tendsto (fun k : ℕ => ‖A ^ k‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using (tendsto_powers_of_forall_mulVec A h).norm
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hp.eventually_lt_const zero_lt_one)
  let k := max N 1
  have hk : k ≠ 0 := Nat.ne_of_gt (zero_lt_one.trans_le (le_max_right N 1))
  have hsmall : ‖A ^ k‖ < 1 := hN k (le_max_left N 1)
  by_contra! hρ
  exact (not_lt_of_ge ((one_le_pow₀ hρ).trans (gelfandRadius_pow_le_norm_pow A hk))) hsmall

/-- Every solution of the linear recurrence tends to zero exactly when its matrix has a
geometric power bound. This quantifies over trajectories with arbitrary initial vectors. -/
theorem hasGeometricPowerBound_iff_all_trajectories_tendsto (A : Matrix ι ι 𝕜) :
    HasGeometricPowerBound A ↔
      ∀ x : ℕ → ι → 𝕜, (∀ k, x (k + 1) = A.mulVec (x k)) → Tendsto x atTop (𝓝 0) := by
  constructor
  · intro h x hx
    exact (tendsto_pow_mulVec_of_hasGeometricPowerBound A h (x 0)).congr
      (fun k => (trajectory_eq_pow_mulVec A hx k).symm)
  · intro h
    apply (hasGeometricPowerBound_iff_tendsto_pow_mulVec A).mpr
    intro v
    apply h (fun k => (A ^ k).mulVec v)
    intro k
    rw [pow_succ', Matrix.mulVec_mulVec]

/-- Equivalent choices of matrix norm give the same geometric stability condition.
If a second norm `N` is bounded above and below by positive multiples of the row-sum norm,
only the positive prefactor needs to change. -/
theorem hasGeometricPowerBound_iff_of_comparable (A : Matrix ι ι 𝕜)
    (N : Matrix ι ι 𝕜 → ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : ∀ B, ‖B‖ ≤ a * N B ∧ N B ≤ b * ‖B‖) :
    HasGeometricPowerBound A ↔
      ∃ C : ℝ, 0 < C ∧ ∃ r ∈ Ico (0 : ℝ) 1, ∀ k : ℕ, N (A ^ k) ≤ C * r ^ k := by
  constructor
  · rintro ⟨C, hC, r, hr, h⟩
    refine ⟨b * C, mul_pos hb hC, r, hr, fun k => ?_⟩
    rw [mul_assoc]
    exact (hab (A ^ k)).2.trans (mul_le_mul_of_nonneg_left (h k) hb.le)
  · rintro ⟨C, hC, r, hr, h⟩
    refine ⟨a * C, mul_pos ha hC, r, hr, fun k => ?_⟩
    rw [mul_assoc]
    exact (hab (A ^ k)).1.trans (mul_le_mul_of_nonneg_left (h k) ha.le)

end NormedField

/-- A complex matrix has spectral radius below one exactly when every root of its
characteristic polynomial lies inside the open unit disk. -/
theorem spectralRadius_lt_one_iff_roots (A : Matrix ι ι ℂ) :
    spectralRadius ℂ A < 1 ↔ ∀ z : ℂ, A.charpoly.IsRoot z → ‖z‖ < 1 := by
  constructor
  · intro h z hz
    have hle : (‖z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ A := by
      have hm : z ∈ spectrum ℂ A := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hz
      rw [spectralRadius_eq_of_unital]
      exact le_iSup₂ (f := fun w : ℂ => fun _ : w ∈ spectrum ℂ A => (‖w‖₊ : ℝ≥0∞)) z hm
    exact_mod_cast hle.trans_lt h
  · intro h
    by_cases hs : (spectrum ℂ A).Nonempty
    · refine spectrum.spectralRadius_lt_of_forall_lt_of_nonempty hs (r := 1) fun z hz => ?_
      exact_mod_cast h z (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz)
    · rw [Set.not_nonempty_iff_eq_empty] at hs
      simp [spectralRadius_eq_of_unital, hs]

private theorem spectralRadius_lt_one_iff_gelfandRadius_lt_one (A : Matrix ι ι ℂ) :
    spectralRadius ℂ A < 1 ↔ gelfandRadius A < 1 := by
  rw [spectrum.spectralRadius_eq_gelfandRadius, ← ENNReal.ofReal_one,
    ENNReal.ofReal_lt_ofReal_iff zero_lt_one]

/-- A complex matrix admits a geometric bound exactly when its eigenvalues have modulus < 1. -/
theorem complex_roots_iff_hasGeometricPowerBound (A : Matrix ι ι ℂ) :
    (∀ z : ℂ, A.charpoly.IsRoot z → ‖z‖ < 1) ↔ HasGeometricPowerBound A :=
  (spectralRadius_lt_one_iff_roots A).symm.trans
    ((spectralRadius_lt_one_iff_gelfandRadius_lt_one A).trans
      (hasGeometricPowerBound_iff_gelfandRadius_lt_one A).symm)

/-- At every rate strictly above the spectral radius, the powers of a complex matrix are
bounded by a positive constant times the powers of that rate. -/
theorem complex_norm_pow_le_at_rate (A : Matrix ι ι ℂ) {r : ℝ}
    (h : spectralRadius ℂ A < ENNReal.ofReal r) : ∃ C > 0, ∀ k : ℕ, ‖A ^ k‖ ≤ C * r ^ k := by
  have hr : 0 < r := ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le h)
  rw [spectrum.spectralRadius_eq_gelfandRadius, ENNReal.ofReal_lt_ofReal_iff hr] at h
  exact norm_pow_le_mul_pow_of_gelfandRadius_lt A h

private theorem gelfandRadius_complexification (A : Matrix ι ι ℝ) :
    gelfandRadius (A.map Complex.ofReal) = gelfandRadius A := by
  refine gelfandRadius_eq_of_norm_pow_eq fun k => ?_
  have h : (A.map Complex.ofReal) ^ k = (A ^ k).map Complex.ofReal :=
    (map_pow Complex.ofRealHom.mapMatrix A k).symm
  rw [h, Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
  simp only [Matrix.map_apply, Complex.nnNorm_real]

/-- A real matrix admits a geometric bound exactly when the roots of the characteristic
polynomial of its complexification have modulus < 1. -/
theorem real_roots_iff_hasGeometricPowerBound (A : Matrix ι ι ℝ) :
    (∀ z : ℂ, (A.map Complex.ofReal).charpoly.IsRoot z → ‖z‖ < 1) ↔
      HasGeometricPowerBound A := by
  rw [hasGeometricPowerBound_iff_gelfandRadius_lt_one, ← gelfandRadius_complexification A,
    ← spectralRadius_lt_one_iff_gelfandRadius_lt_one, spectralRadius_lt_one_iff_roots]

/-- **Power bound for a real matrix at a prescribed rate.** Let `r` exceed the spectral
radius of the complexification of `A`, so the threshold includes nonreal eigenvalues.
Then there is `C > 0` such that `‖A^k‖ ≤ C r^k` in the maximum absolute row-sum norm
for every natural `k`. -/
theorem real_norm_pow_le_at_rate (A : Matrix ι ι ℝ) {r : ℝ}
    (h : spectralRadius ℂ (A.map Complex.ofReal) < ENNReal.ofReal r) :
    ∃ C > 0, ∀ k : ℕ, ‖A ^ k‖ ≤ C * r ^ k := by
  have hr : 0 < r := ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le h)
  rw [spectrum.spectralRadius_eq_gelfandRadius, gelfandRadius_complexification,
    ENNReal.ofReal_lt_ofReal_iff hr] at h
  exact norm_pow_le_mul_pow_of_gelfandRadius_lt A h

end MathlibExt.Analysis.ODE.LinearDifferenceStability
