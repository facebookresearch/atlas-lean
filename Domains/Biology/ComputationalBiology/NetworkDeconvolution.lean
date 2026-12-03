/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Instances.Matrix
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# The network deconvolution closed form

Network deconvolution (Feizi, Marbach, Médard and Kellis) models an observed matrix of
dependencies among `p` variables as the sum over all paths of the products of their direct edge
weights: with `G_dir` the matrix of direct dependencies,
`G_obs = G_dir + G_dir ^ 2 + G_dir ^ 3 + ⋯`. When the spectral radius `ρ(G_dir)` is less than one,
the series converges, `G_obs = G_dir (1 - G_dir)⁻¹` and `G_dir = G_obs (1 + G_obs)⁻¹`. A
diagonalization `G_obs = U Σ_obs U⁻¹` gives `G_dir = U Σ_dir U⁻¹`, whose eigenvalues are
`λ_dir = λ_obs / (1 + λ_obs)`, so that `λ_obs = λ_dir / (1 - λ_dir)`. A symmetric observed
matrix is diagonalized by an orthogonal `U`, and a real `λ_dir` lies in `(-1, 1)` exactly when
`λ_obs > -1 / 2`.

The spectral radius of a real matrix is that of its complexification, the largest modulus of a
complex eigenvalue (`spectralRadius ℂ (G.map (algebraMap ℝ ℂ))`, as in `Matrix.IsHurwitz`).

## Main results

* `network_deconvolution_closed_form`: under `ρ(G_dir) < 1`, the series of the powers
  `G_dir ^ (k + 1)` converges, its sum `G_obs` is `G_dir (1 - G_dir)⁻¹`, `1 + G_obs` is invertible
  and `G_dir = G_obs (1 + G_obs)⁻¹`; the eigenvalue filter of a diagonalization of `G_obs`; and
  the orthogonal diagonalization of a symmetric `G_obs`.

## References

* S. Feizi, D. Marbach, M. Médard and M. Kellis, "Network deconvolution as a general method to
  distinguish direct dependencies in networks", *Nature Biotechnology* 31 (2013), 726–733,
  Methods, "Network deconvolution", Steps 1 and 2. https://doi.org/10.1038/nbt.2635
-/

namespace Domains.Biology.ComputationalBiology.NetworkDeconvolution

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If `M = U D U⁻¹` with `D = diagonal d` and `1 + M` is invertible, then every `1 + d i` is
nonzero, and a matrix `A` with `A (1 + M) = M` is `U (diagonal (d / (1 + d))) U⁻¹`. -/
private theorem eq_conj_diagonal {𝕜 : Type*} [Field 𝕜] {A M U : Matrix n n 𝕜} {d : n → 𝕜}
    (hU : IsUnit U) (hM : M = U * diagonal d * U⁻¹) (h1 : IsUnit (1 + M))
    (hA : A * (1 + M) = M) :
    (∀ i, 1 + d i ≠ 0) ∧ A = U * diagonal (fun i ↦ d i / (1 + d i)) * U⁻¹ := by
  have hdet : IsUnit U.det := (isUnit_iff_isUnit_det U).1 hU
  have hUU : U * U⁻¹ = 1 := mul_nonsing_inv _ hdet
  have hUU' : U⁻¹ * U = 1 := nonsing_inv_mul _ hdet
  have h1M : 1 + M = U * diagonal (fun i ↦ 1 + d i) * U⁻¹ := by
    calc 1 + M = U * 1 * U⁻¹ + U * diagonal d * U⁻¹ := by rw [Matrix.mul_one, hUU, hM]
      _ = U * (1 + diagonal d) * U⁻¹ := by rw [Matrix.mul_add, Matrix.add_mul]
      _ = U * diagonal (fun i ↦ 1 + d i) * U⁻¹ := by rw [← diagonal_one, diagonal_add]
  have hne : ∀ i, 1 + d i ≠ 0 := by
    have := (isUnit_iff_isUnit_det _).1 h1
    rw [h1M, det_mul, det_mul, det_diagonal, det_nonsing_inv, mul_right_comm,
      Ring.mul_inverse_cancel _ hdet, one_mul, isUnit_iff_ne_zero] at this
    exact fun i ↦ Finset.prod_ne_zero_iff.1 this i (Finset.mem_univ i)
  refine ⟨hne, (IsUnit.mul_left_inj h1).1 ?_⟩
  have hd : diagonal d = diagonal (fun i ↦ d i / (1 + d i)) * diagonal (fun i ↦ 1 + d i) := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    exact (div_mul_cancel₀ (d i) (hne i)).symm
  rw [hA, h1M, hM, hd]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U⁻¹ U, hUU', Matrix.one_mul]

/-- The scalar filter `λ ↦ λ / (1 + λ)` is inverted by `μ ↦ μ / (1 - μ)`. -/
private theorem eq_div_one_sub {𝕜 : Type*} [Field 𝕜] {x : 𝕜} (hx : 1 + x ≠ 0) :
    x = x / (1 + x) / (1 - x / (1 + x)) := by
  have : 1 - x / (1 + x) = 1 / (1 + x) := by field_simp; ring
  rw [this, div_div_eq_mul_div, div_one, div_mul_cancel₀ x hx]

/-- For real `x ≠ -1`, `x / (1 + x)` lies in `(-1, 1)` exactly when `x > -1 / 2`. -/
private theorem div_one_add_mem_Ioo_iff {x : ℝ} (hx : 1 + x ≠ 0) :
    (-1 < x / (1 + x) ∧ x / (1 + x) < 1) ↔ -1 / 2 < x := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have : 1 < x / (1 + x) := by rw [lt_div_iff_of_neg hneg]; linarith
    constructor
    · rintro ⟨-, h⟩
      linarith
    · intro h
      linarith
  · rw [lt_div_iff₀ hpos, div_lt_one hpos]
    constructor
    · rintro ⟨h, -⟩
      linarith
    · intro h
      constructor <;> linarith

/-- **Network deconvolution closed form** (Feizi et al. 2013, Methods, "Network deconvolution",
Steps 1 and 2). Let `G_dir` be a real matrix of direct dependencies among finitely many variables,
with spectral radius `ρ(G_dir) < 1`: every complex eigenvalue has modulus less than one. Under the
network convolution model the observed matrix is the sum over all path lengths `k ≥ 1`,

`G_obs = G_dir + G_dir ^ 2 + G_dir ^ 3 + ⋯ = ∑' k, G_dir ^ (k + 1)`.

Then:

1. the series converges, `1 - G_dir` is invertible and `G_obs = G_dir (1 - G_dir)⁻¹`;
2. `1 + G_obs` is invertible and `G_dir = G_obs (1 + G_obs)⁻¹`;
3. if `G_obs = U Σ_obs U⁻¹` over `ℂ`, with `U` invertible and `Σ_obs` diagonal with entries
   `λ_obs i`, then every `1 + λ_obs i` is nonzero and `G_dir = U Σ_dir U⁻¹`, where `Σ_dir` is
   diagonal with entries `λ_dir i = λ_obs i / (1 + λ_obs i)`, and
   `λ_obs i = λ_dir i / (1 - λ_dir i)`;
4. if `G_obs` is symmetric, then `U` can be taken real and orthogonal: `G_obs = U Σ_obs U⁻¹` and
   `G_dir = U Σ_dir U⁻¹` with `U` orthogonal and real `λ_obs i`, and each real `λ_dir i` lies in
   `(-1, 1)` if and only if `λ_obs i > -1 / 2`.

The spectral radius is that of the complexification, `spectralRadius ℂ (G.map (algebraMap ℝ ℂ))`,
and the sum `∑'` is the sum of the series in the entrywise topology. A diagonalization over `ℝ`
is one over `ℂ` after the inclusion `ℝ → ℂ`. Feizi et al. state the two closed forms and the
eigenvalue map `λ_dir = λ_obs / (1 + λ_obs)`; the inverse map and the `-1 / 2` criterion are
scalar algebra, and the orthogonal `U` is the spectral theorem for real symmetric matrices. -/
public theorem network_deconvolution_closed_form (Gdir : Matrix n n ℝ)
    (hρ : spectralRadius ℂ (Gdir.map (algebraMap ℝ ℂ)) < 1) :
    let Gobs := ∑' k, Gdir ^ (k + 1)
    Summable (fun k ↦ Gdir ^ (k + 1)) ∧ IsUnit (1 - Gdir) ∧ Gobs = Gdir * (1 - Gdir)⁻¹ ∧
      IsUnit (1 + Gobs) ∧ Gdir = Gobs * (1 + Gobs)⁻¹ ∧
      (∀ (U : Matrix n n ℂ) (d : n → ℂ), IsUnit U →
        Gobs.map (algebraMap ℝ ℂ) = U * diagonal d * U⁻¹ →
          (∀ i, 1 + d i ≠ 0) ∧
            Gdir.map (algebraMap ℝ ℂ) = U * diagonal (fun i ↦ d i / (1 + d i)) * U⁻¹ ∧
            ∀ i, d i = d i / (1 + d i) / (1 - d i / (1 + d i))) ∧
      (Gobs.IsSymm → ∃ U ∈ orthogonalGroup n ℝ, ∃ d : n → ℝ,
        Gobs = U * diagonal d * U⁻¹ ∧ Gdir = U * diagonal (fun i ↦ d i / (1 + d i)) * U⁻¹ ∧
          ∀ i, (-1 < d i / (1 + d i) ∧ d i / (1 + d i) < 1 ↔ -1 / 2 < d i)) := by
  intro Gobs
  have hu : IsUnit (1 - Gdir) := isUnit_one_sub_of_spectralRadius_lt_one hρ
  have hdet : IsUnit (1 - Gdir).det := (isUnit_iff_isUnit_det _).1 hu
  set N := (1 - Gdir)⁻¹
  -- The Neumann series, shifted by one power.
  have hsum : HasSum (fun k ↦ Gdir ^ (k + 1)) (Gdir * N) := by
    simpa only [pow_succ'] using (hasSum_pow_of_spectralRadius_lt_one hρ).mul_left Gdir
  have hGobs : Gobs = Gdir * N := hsum.tsum_eq
  -- `N = (1 - Gdir)⁻¹` commutes with `Gdir`, and `1 + Gobs = N`.
  have hl : (1 - Gdir) * N = 1 := mul_nonsing_inv _ hdet
  have hr : N * (1 - Gdir) = 1 := nonsing_inv_mul _ hdet
  have hcomm : Gdir * N = N * Gdir := by
    have h1 : N - Gdir * N = 1 := by rw [← hl, Matrix.sub_mul, Matrix.one_mul]
    have h2 : N - N * Gdir = 1 := by rw [← hr, Matrix.mul_sub, Matrix.mul_one]
    have := h1.trans h2.symm
    rwa [sub_right_inj] at this
  have hN : 1 + Gobs = N := by
    rw [hGobs, ← hr, hcomm, Matrix.mul_sub, Matrix.mul_one, sub_add_cancel]
  have hu1 : IsUnit (1 + Gobs) := by
    rw [hN]
    exact isUnit_nonsing_inv_iff.2 hu
  have hGdir : Gdir * (1 + Gobs) = Gobs := by
    rw [hN, hGobs]
  have hdir : Gdir = Gobs * (1 + Gobs)⁻¹ := by
    calc Gdir = Gdir * (1 + Gobs) * (1 + Gobs)⁻¹ := by
          rw [Matrix.mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hu1),
            Matrix.mul_one]
      _ = Gobs * (1 + Gobs)⁻¹ := by rw [hGdir]
  refine ⟨hsum.summable, hu, hGobs, hu1, hdir, fun U d hU hM ↦ ?_, fun hS ↦ ?_⟩
  · -- The eigenvalue filter, over `ℂ`.
    have hmap1 : (1 + Gobs).map (algebraMap ℝ ℂ) = 1 + Gobs.map (algebraMap ℝ ℂ) := by
      rw [Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _)]
    have h1 : IsUnit (1 + Gobs.map (algebraMap ℝ ℂ)) := by
      rw [← hmap1, ← RingHom.mapMatrix_apply]
      exact hu1.map _
    have hA : Gdir.map (algebraMap ℝ ℂ) * (1 + Gobs.map (algebraMap ℝ ℂ)) =
        Gobs.map (algebraMap ℝ ℂ) := by
      rw [← hmap1, ← Matrix.map_mul, hGdir]
    obtain ⟨hne, heq⟩ := eq_conj_diagonal hU hM h1 hA
    exact ⟨hne, heq, fun i ↦ eq_div_one_sub (hne i)⟩
  · -- A symmetric `G_obs`: the spectral theorem.
    have hH : Gobs.IsHermitian := isHermitian_iff_isSymm.2 hS
    set U : Matrix n n ℝ := (hH.eigenvectorUnitary : Matrix n n ℝ)
    have hUU : U * star U = 1 := mem_unitaryGroup_iff.1 hH.eigenvectorUnitary.2
    have hinv : U⁻¹ = star U := inv_eq_right_inv hUU
    have hUunit : IsUnit U := (isUnit_iff_isUnit_det U).2 (isUnit_det_of_right_inverse hUU)
    have hM : Gobs = U * diagonal hH.eigenvalues * U⁻¹ := by
      conv_lhs => rw [hH.spectral_theorem]
      rw [hinv, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp]
    have hmem : U ∈ orthogonalGroup n ℝ := by
      rw [mem_orthogonalGroup_iff]
      simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hUU
    obtain ⟨hne, heq⟩ := eq_conj_diagonal hUunit hM hu1 hGdir
    exact ⟨U, hmem, hH.eigenvalues, hM, heq, fun i ↦ div_one_add_mem_Ioo_iff (hne i)⟩

end Domains.Biology.ComputationalBiology.NetworkDeconvolution
