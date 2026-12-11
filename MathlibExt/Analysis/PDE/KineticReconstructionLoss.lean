/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Curvature of finite least-squares reconstruction

At exact data the residual part of the Hessian vanishes. In a square observation system,
two equal sensitivity rows then force a singular Hessian. This calculation does not assume
that the observation map itself is linear.
-/

@[expose] public noncomputable section

open Filter Matrix
open scoped Topology

namespace KineticReconstruction

/-- For a finite observation family of size `L`, the loss at `k` is
`L⁻¹ ∑ l, (M l k - y l)² / 2`. The empty family's loss is zero.
Sources: Hellmuth, Klingenberg, Li and Tang, arXiv:2309.05004v5, (7). -/
def loss {X ι : Type*} [Fintype ι] (M : ι → X → ℝ) (y : ι → ℝ) (k : X) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ l, (2 : ℝ)⁻¹ * (M l k - y l) ^ 2

/-- For every finite observation family, data sampled at `k` have zero loss there.
Sources: Hellmuth, Klingenberg, Li and Tang, arXiv:2309.05004v5, (6)–(7). -/
@[simp] theorem loss_exact {X ι : Type*} [Fintype ι] (M : ι → X → ℝ) (k : X) :
    loss M (fun l => M l k) k = 0 := by simp [loss]

/-- On a product of real coordinate lines the `i`-th partial derivative is the Fréchet
 derivative evaluated on the `i`-th unit vector (zero at nondifferentiability).
Sources: Hellmuth, Klingenberg, Li and Tang, arXiv:2309.05004v5, (9), (13). -/
def coordDeriv {κ : Type*} [DecidableEq κ] (F : (κ → ℝ) → ℝ)
    (i : κ) (k : κ → ℝ) : ℝ := fderiv ℝ F k (Pi.single i 1)

/-- The real coordinate Hessian at `k` has entry `(i,j)` equal to the `i`-th partial
 derivative of the `j`-th partial derivative, using totalized Fréchet derivatives.
Sources: Hellmuth, Klingenberg, Li and Tang, arXiv:2309.05004v5, (13). -/
def hessian {κ : Type*} [DecidableEq κ] (F : (κ → ℝ) → ℝ)
    (k : κ → ℝ) : Matrix κ κ ℝ := fun i j => coordDeriv (coordDeriv F j) i k

private theorem coord_weighted_sum {ι κ : Type*} [Fintype ι] [Finite κ] [DecidableEq κ]
    (c : ℝ) (F : ι → (κ → ℝ) → ℝ) (k : κ → ℝ) (i : κ)
    (h : ∀ l, DifferentiableAt ℝ (F l) k) :
    coordDeriv (fun p => c * ∑ l, F l p) i k = c * ∑ l, coordDeriv (F l) i k := by
  letI := Fintype.ofFinite κ
  unfold coordDeriv
  rw [fderiv_const_mul (DifferentiableAt.fun_sum (u := Finset.univ) (fun l _ => h l)),
    fderiv_fun_sum (u := Finset.univ) (fun l _ => h l)]
  simp

private theorem coord_loss {ι κ : Type*} [Fintype ι] [Finite κ] [DecidableEq κ]
    (M : ι → (κ → ℝ) → ℝ) (y : ι → ℝ) (k : κ → ℝ) (i : κ)
    (h : ∀ l, DifferentiableAt ℝ (M l) k) :
    coordDeriv (loss M y) i k =
      (Fintype.card ι : ℝ)⁻¹ * ∑ l, (M l k - y l) * coordDeriv (M l) i k := by
  letI := Fintype.ofFinite κ
  unfold loss
  rw [coord_weighted_sum _ (fun l p => (2 : ℝ)⁻¹ * (M l p - y l) ^ 2) k i (fun l => by
    have d := (h l).sub_const (y l)
    simpa only [pow_two] using (d.fun_mul d).const_mul (2 : ℝ)⁻¹)]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  have d := (h l).hasFDerivAt.sub_const (y l)
  unfold coordDeriv
  simp only [pow_two]
  rw [((d.fun_mul d).const_mul (2 : ℝ)⁻¹).fderiv]
  simp only [_root_.smul_apply, _root_.add_apply, smul_eq_mul]
  ring

/-- For finite real parameter and measurement spaces, suppose each measurement is
 differentiable throughout a neighborhood of `k`, and its `j`-th partial is differentiable
 at `k`. The `(i,j)` entry of the loss Hessian is the mean of the products of measurement
 partials plus the residuals times the measurement Hessian entries.
Sources: Hellmuth, Klingenberg, Li and Tang, arXiv:2309.05004v5, (13). -/
theorem hessian_loss_apply {ι κ : Type*} [Fintype ι] [Finite κ] [DecidableEq κ]
    (M : ι → (κ → ℝ) → ℝ) (y : ι → ℝ) (k : κ → ℝ) (i j : κ)
    (h : ∀ᶠ p in 𝓝 k, ∀ l, DifferentiableAt ℝ (M l) p)
    (h' : ∀ l, DifferentiableAt ℝ (coordDeriv (M l) j) k) :
    hessian (loss M y) k i j = (Fintype.card ι : ℝ)⁻¹ * ∑ l,
      (coordDeriv (M l) i k * coordDeriv (M l) j k +
        (M l k - y l) * hessian (M l) k i j) := by
  letI := Fintype.ofFinite κ
  have he : coordDeriv (loss M y) j =ᶠ[𝓝 k] fun p =>
      (Fintype.card ι : ℝ)⁻¹ * ∑ l, (M l p - y l) * coordDeriv (M l) j p := by
    filter_upwards [h] with p hp using coord_loss M y p j hp
  change fderiv ℝ (coordDeriv (loss M y) j) k _ = _
  rw [he.fderiv_eq]
  change coordDeriv (fun p => _) i k = _
  rw [coord_weighted_sum _ (fun l p => (M l p - y l) * coordDeriv (M l) j p) k i
    (fun l => ((h.self_of_nhds l).sub_const _).mul (h' l))]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  have d := ((h.self_of_nhds l).hasFDerivAt.sub_const (y l)).fun_mul (h' l).hasFDerivAt
  change fderiv ℝ (fun p => (M l p - y l) * coordDeriv (M l) j p) k (Pi.single i 1) = _
  rw [d.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  change _ = fderiv ℝ (M l) k (Pi.single i 1) * coordDeriv (M l) j k +
    (M l k - y l) * fderiv ℝ (coordDeriv (M l) j) k (Pi.single i 1)
  ring

/-- For a square finite observation system at exact data, assume the measurements are
 differentiable near `k` and their partials differentiable at `k`. If two distinct
 measurements have identical coordinate gradients there, the loss Hessian has determinant zero.
Sources: Hellmuth, Klingenberg, Li and Tang, arXiv:2309.05004v5, (6), (13),
proof of Proposition 3.2 (the coincident-row case). -/
theorem det_hessian_eq_zero_of_repeated_gradient {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : κ → (κ → ℝ) → ℝ) (k : κ → ℝ) {a b : κ} (hab : a ≠ b)
    (h : ∀ᶠ p in 𝓝 k, ∀ l, DifferentiableAt ℝ (M l) p)
    (h' : ∀ l j, DifferentiableAt ℝ (coordDeriv (M l) j) k)
    (heq : ∀ i, coordDeriv (M a) i k = coordDeriv (M b) i k) :
    (hessian (loss M (fun l => M l k)) k).det = 0 := by
  let J : Matrix κ κ ℝ := fun l i => coordDeriv (M l) i k
  have he : hessian (loss M (fun l => M l k)) k = (Fintype.card κ : ℝ)⁻¹ • (Jᵀ * J) := by
    ext i j
    change hessian _ k i j = (Fintype.card κ : ℝ)⁻¹ * (Jᵀ * J) i j
    rw [hessian_loss_apply M _ k i j h (fun l => h' l j), Matrix.mul_apply]
    simp only [sub_self, zero_mul, add_zero]
    rfl
  rw [he, Matrix.det_smul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_zero_of_row_eq hab (show J a = J b from funext heq)]
  simp

/-- On a set `U` in a metric space, `k` belongs to `U` and strictly minimizes `F` against
 every other point of `U`; every sequence in `U` with values tending to `F k` tends to `k`.
Sources: Hellmuth, Klingenberg, Li and Tang, arXiv:2309.05004v5, Definition 3.1. -/
def TikhonovAt {X : Type*} [MetricSpace X] (F : X → ℝ) (U : Set X) (k : X) : Prop :=
  k ∈ U ∧ (∀ p ∈ U, p ≠ k → F k < F p) ∧ ∀ u : ℕ → X, (∀ n, u n ∈ U) →
    Tendsto (fun n => F (u n)) atTop (𝓝 (F k)) → Tendsto u atTop (𝓝 k)

/-- If `k ∈ U` and `F p - F k ≥ c dist(p,k)²` on `U` for some `c > 0`, then `k`
 is its unique minimum on `U` and every minimizing sequence in `U` converges to `k`.
Sources: Derived here from quadratic growth; the criterion of well-posedness is
Hellmuth, Klingenberg, Li and Tang, arXiv:2309.05004v5, Definition 3.1. -/
theorem tikhonovAt_of_quadratic_growth {X : Type*} [MetricSpace X] (F : X → ℝ)
    (U : Set X) (k : X) (hk : k ∈ U) (c : ℝ) (hc : 0 < c)
    (hg : ∀ p ∈ U, c * dist p k ^ 2 ≤ F p - F k) : TikhonovAt F U k := by
  refine ⟨hk, ?_, ?_⟩
  · intro p hp hne
    have hpos := mul_pos hc (sq_pos_of_pos (dist_pos.mpr hne))
    linarith [hg p hp]
  · intro u hu hlim
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hpos := mul_pos hc (sq_pos_of_pos hε)
    filter_upwards [hlim.eventually_lt_const (show F k < F k + c * ε ^ 2 by linarith)] with n hn
    by_contra! hnε
    have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hnε 2) hc.le
    linarith [hg (u n) (hu n)]

end KineticReconstruction
