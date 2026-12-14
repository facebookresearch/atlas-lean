/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.ODE.Basic
public import MathlibExt.Combinatorics.EndpointMapMultigraph.WeightedLaplacian
import Mathlib

/-!
# Synchronous invariance and variational splitting for diffusively coupled oscillators

For `N` identical `m`-dimensional oscillators with internal dynamics `f` and coupling
function `H`, coupled through the weighted graph Laplacian with strength `σ`,
`WantedExt.Dynamics.DiffusivelyCoupledOscillators.coupledField` is the coupled field,
`WantedExt.Dynamics.DiffusivelyCoupledOscillators.linearizedField` its linearization at a
synchronous profile, and `WantedExt.Dynamics.DiffusivelyCoupledOscillators.modalField` the
decoupled modal variational field.

## Main results

* `WantedExt.Dynamics.DiffusivelyCoupledOscillators.sync_invariance_variational_splitting`:
  for `N ≥ 2` oscillators of dimension `m ≥ 1` with smooth (`C^∞`) `f` and `H`, coupled
  through the Laplacian of nonnegative edge weights `w` with any real strength `σ`: the
  synchronous subspace is invariant (synchronized states evolve by `f`, and synchronized
  curves solve the coupled system iff the synchronous profile solves the single-oscillator
  equation); the derivative of the coupled field at a synchronous state is the linearized
  field; eigenvectors of the Laplacian split the linearized field into modal fields;
  Laplacian eigenvalues are nonnegative; the linearized field preserves the zero-sum
  subspace; and there is a complete orthonormal eigenbasis containing the normalized
  constant vector along which projection commutes with the fields.

Sources: L. M. Pecora and T. L. Carroll, "Master stability functions for synchronized
coupled systems", _Physical Review Letters_ 80 (1998), no. 10, 2109–2112, Equations (1)–(4),
https://doi.org/10.1103/PhysRevLett.80.2109; A. Arenas, A. Díaz-Guilera, J. Kurths,
Y. Moreno, and C. Zhou, "Synchronization in complex networks", _Physics Reports_ 469 (2008),
no. 3, 93–153, Section 3.1, https://doi.org/10.1016/j.physrep.2008.09.002.
-/

@[expose] public section

namespace WantedExt.Dynamics.DiffusivelyCoupledOscillators

open Matrix
open scoped ContDiff
open EndpointMapMultigraph

/-- **Diffusively coupled oscillator field.** For $N$ identical $m$-dimensional oscillators with
internal dynamics $f$ and coupling (output) function $H$, coupled through the weighted graph
Laplacian $L$ of `EndpointMapMultigraph.laplacian` with strength $\sigma$, the $i$-th component
is $F(X)_i = f(X_i) - \sigma \sum_j L_{ij}\, H(X_j)$
(L. M. Pecora and T. L. Carroll, Equation (1)). -/
noncomputable def coupledField {m N : ℕ} {ι : Type*} [DecidableEq ι] [Fintype ι]
    (end₁ end₂ : ι → Fin N) (w : ι → ℝ) (σ : ℝ)
    (f H : (Fin m → ℝ) → (Fin m → ℝ)) (X : Fin N → Fin m → ℝ) : Fin N → Fin m → ℝ :=
  fun i => f (X i) - σ • ∑ j, (laplacian end₁ end₂ w) i j • H (X j)

/-- **Linearized coupled field at a synchronous profile.**
For a curve $s$ and time $t$, write $A(t)$ and $B(t)$ for the real Fréchet derivatives of $f$ and
$H$ at $s(t)$, respectively, with each derivative taken as zero if that map is not differentiable
there. This field sends a perturbation $\delta$ to the vector with component
$A(t)\delta_i-\sigma\sum_j L_{ij} B(t)\delta_j$ at node $i$ (Pecora and Carroll, Equation (3), in
the differentiable setting). -/
noncomputable def linearizedField {m N : ℕ} {ι : Type*} [DecidableEq ι] [Fintype ι]
    (end₁ end₂ : ι → Fin N) (w : ι → ℝ) (σ : ℝ)
    (f H : (Fin m → ℝ) → (Fin m → ℝ)) (s : ℝ → Fin m → ℝ) (t : ℝ)
    (δ : Fin N → Fin m → ℝ) : Fin N → Fin m → ℝ :=
  fun i => fderiv ℝ f (s t) (δ i)
    - σ • ∑ j, (laplacian end₁ end₂ w) i j • fderiv ℝ H (s t) (δ j)

/-- **Decoupled modal variational field.**
For a curve $s$, time $t$ and real parameters $\sigma,\lambda$, the modal field is the map
$M_{t,\lambda}(y)=Df(s(t))y-\sigma\lambda\,DH(s(t))y$. Here $D$ is the real Fréchet derivative,
taken as zero at a point of nondifferentiability (Pecora and Carroll, Equation (4), in the
differentiable setting). -/
noncomputable def modalField {m : ℕ}
    (f H : (Fin m → ℝ) → (Fin m → ℝ)) (s : ℝ → Fin m → ℝ) (t σ lam : ℝ)
    (y : Fin m → ℝ) : Fin m → ℝ :=
  fderiv ℝ f (s t) y - (σ * lam) • fderiv ℝ H (s t) y

/-- Row sums of the weighted Laplacian vanish. -/
private theorem laplacian_row_sum_eq_zero {N : ℕ} {ι : Type*} [DecidableEq ι] [Fintype ι]
    (end₁ end₂ : ι → Fin N) (w : ι → ℝ) (i : Fin N) :
    ∑ j, (laplacian end₁ end₂ w) i j = 0 := by
  have h := congrFun (laplacian_mulVec_one end₁ end₂ w) i
  simpa [Matrix.mulVec, dotProduct] using h

/-- Column sums of the weighted Laplacian vanish, by symmetry and `laplacian_mulVec_one`. -/
private theorem laplacian_col_sum_eq_zero {N : ℕ} {ι : Type*} [DecidableEq ι] [Fintype ι]
    (end₁ end₂ : ι → Fin N) (w : ι → ℝ) (j : Fin N) :
    ∑ i, (laplacian end₁ end₂ w) i j = 0 := by
  have hT := laplacian_transpose end₁ end₂ w
  have h : (∑ i, (laplacian end₁ end₂ w) i j)
      = ∑ i, (laplacian end₁ end₂ w)ᵀ j i :=
    Finset.sum_congr rfl fun i _ => (Matrix.transpose_apply _ _ _).symm
  rw [h, hT]
  exact laplacian_row_sum_eq_zero end₁ end₂ w j

/-- Synchronized states evolve by the single-oscillator field. -/
private theorem sync_static {m N : ℕ} {ι : Type*} [DecidableEq ι] [Fintype ι]
    (end₁ end₂ : ι → Fin N) (w : ι → ℝ) (σ : ℝ)
    (f H : (Fin m → ℝ) → (Fin m → ℝ)) (s : Fin m → ℝ) :
    coupledField end₁ end₂ w σ f H (fun _ => s) = fun _ => f s := by
  funext i
  simp only [coupledField]
  rw [← Finset.sum_smul, laplacian_row_sum_eq_zero end₁ end₂ w i, zero_smul, smul_zero,
    sub_zero]

/-- For at least two oscillators (`2 ≤ N`), synchronized curves solve the coupled system iff the
profile solves the single-oscillator field. -/
private theorem sync_dynamic {m N : ℕ} {ι : Type*} [DecidableEq ι] [Fintype ι]
    (hN : 2 ≤ N)
    (end₁ end₂ : ι → Fin N) (w : ι → ℝ) (σ : ℝ)
    (f H : (Fin m → ℝ) → (Fin m → ℝ)) (J : Set ℝ) (s : ℝ → Fin m → ℝ) :
    IsIntegralCurveOn (fun t _ => s t)
        (fun _ => coupledField end₁ end₂ w σ f H) J
        ↔ IsIntegralCurveOn s (fun _ => f) J := by
  simp only [IsIntegralCurveOn]
  refine forall₂_congr fun t _ => ?_
  rw [sync_static end₁ end₂ w σ f H (s t), hasDerivWithinAt_pi]
  exact ⟨fun h => h ⟨0, by omega⟩, fun h _ => h⟩

/-- For smooth `f` and `H`, the derivative of the coupled field at a synchronous state is the
linearized field. -/
private theorem fderiv_coupledField_sync {m N : ℕ} {ι : Type*} [DecidableEq ι] [Fintype ι]
    (end₁ end₂ : ι → Fin N) (w : ι → ℝ) (σ : ℝ)
    (f H : (Fin m → ℝ) → (Fin m → ℝ))
    (hf : ContDiff ℝ ∞ f) (hH : ContDiff ℝ ∞ H)
    (s : ℝ → Fin m → ℝ) (t : ℝ) (δ : Fin N → Fin m → ℝ) :
    fderiv ℝ (coupledField end₁ end₂ w σ f H) (fun _ => s t) δ
      = linearizedField end₁ end₂ w σ f H s t δ := by
  set X₀ : Fin N → Fin m → ℝ := fun _ => s t with hX₀
  have hfdiff : Differentiable ℝ f := hf.differentiable (by simp)
  have hHdiff : Differentiable ℝ H := hH.differentiable (by simp)
  have hcomp : ∀ i : Fin N, HasFDerivAt (fun X => coupledField end₁ end₂ w σ f H X i)
      ((fderiv ℝ f (s t)).comp (ContinuousLinearMap.proj i)
        - σ • ∑ j, ((laplacian end₁ end₂ w) i j)
          • (fderiv ℝ H (s t)).comp (ContinuousLinearMap.proj j)) X₀ := by
    intro i
    have h2i : HasFDerivAt (fun X : Fin N → Fin m → ℝ => X i)
        (ContinuousLinearMap.proj i) X₀ := hasFDerivAt_apply (𝕜 := ℝ) i X₀
    have h1f : HasFDerivAt f (fderiv ℝ f (s t))
        ((fun X : Fin N → Fin m → ℝ => X i) X₀) := (hfdiff (s t)).hasFDerivAt
    have hfi : HasFDerivAt (fun X : Fin N → Fin m → ℝ => f (X i))
        ((fderiv ℝ f (s t)).comp (ContinuousLinearMap.proj i)) X₀ :=
      h1f.comp X₀ h2i
    have hHj : ∀ j : Fin N, HasFDerivAt (fun X : Fin N → Fin m → ℝ => H (X j))
        ((fderiv ℝ H (s t)).comp (ContinuousLinearMap.proj j)) X₀ := by
      intro j
      have h2j : HasFDerivAt (fun X : Fin N → Fin m → ℝ => X j)
          (ContinuousLinearMap.proj j) X₀ := hasFDerivAt_apply (𝕜 := ℝ) j X₀
      have h1H : HasFDerivAt H (fderiv ℝ H (s t))
          ((fun X : Fin N → Fin m → ℝ => X j) X₀) := (hHdiff (s t)).hasFDerivAt
      exact h1H.comp X₀ h2j
    have hsum : HasFDerivAt
        (∑ j, ((laplacian end₁ end₂ w) i j) • (fun X : Fin N → Fin m → ℝ => H (X j)))
        (∑ j, ((laplacian end₁ end₂ w) i j)
          • (fderiv ℝ H (s t)).comp (ContinuousLinearMap.proj j)) X₀ :=
      HasFDerivAt.sum fun j _ => (hHj j).const_smul _
    have hsum' : HasFDerivAt
        (fun X : Fin N → Fin m → ℝ => ∑ j, (laplacian end₁ end₂ w) i j • H (X j))
        (∑ j, ((laplacian end₁ end₂ w) i j)
          • (fderiv ℝ H (s t)).comp (ContinuousLinearMap.proj j)) X₀ := by
      refine hsum.congr_of_eventuallyEq ?_
      filter_upwards with X
      simp [Finset.sum_apply, Pi.smul_apply]
    have hsub := hfi.sub (hsum'.const_smul σ)
    refine hsub.congr_of_eventuallyEq ?_
    filter_upwards with X
    simp [coupledField, Pi.sub_apply, Pi.smul_apply]
  have hF : HasFDerivAt (coupledField end₁ end₂ w σ f H)
      (ContinuousLinearMap.pi fun i =>
        (fderiv ℝ f (s t)).comp (ContinuousLinearMap.proj i)
          - σ • ∑ j, ((laplacian end₁ end₂ w) i j)
            • (fderiv ℝ H (s t)).comp (ContinuousLinearMap.proj j)) X₀ :=
    hasFDerivAt_pi.2 hcomp
  have hfd := hF.fderiv
  rw [hfd]
  funext i
  simp [ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, linearizedField,
    ContinuousLinearMap.comp_apply, sub_apply, smul_apply]

/-- Eigenvectors of the Laplacian split the linearized field into modal fields. -/
private theorem linearizedField_modal {m N : ℕ} {ι : Type*} [DecidableEq ι] [Fintype ι]
    (end₁ end₂ : ι → Fin N) (w : ι → ℝ) (σ : ℝ)
    (f H : (Fin m → ℝ) → (Fin m → ℝ))
    (s : ℝ → Fin m → ℝ) (t : ℝ) (lam : ℝ) (v : Fin N → ℝ)
    (hev : (laplacian end₁ end₂ w) *ᵥ v = lam • v) (y : Fin m → ℝ) :
    linearizedField end₁ end₂ w σ f H s t (fun i => v i • y)
      = fun i => v i • modalField f H s t σ lam y := by
  funext i
  simp only [linearizedField, modalField]
  have hevi := congrFun hev i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hevi
  simp only [map_smul, ← mul_smul, ← Finset.sum_smul, hevi, smul_sub]
  congr 1
  congr 1
  ring

/-- For nonnegative weights, every eigenvalue of the weighted Laplacian (on a nonzero
eigenvector) is nonnegative. -/
private theorem eigenvalue_nonneg {N : ℕ} {ι : Type*} [DecidableEq ι] [Fintype ι]
    (end₁ end₂ : ι → Fin N) (w : ι → ℝ) (hw : 0 ≤ w)
    (lam : ℝ) (v : Fin N → ℝ)
    (hev : (laplacian end₁ end₂ w) *ᵥ v = lam • v) (hv : v ≠ 0) :
    0 ≤ lam := by
  have hquad : 0 ≤ v ⬝ᵥ ((laplacian end₁ end₂ w) *ᵥ v) := by
    simpa [star_trivial] using
      (posSemidef_iff_dotProduct_mulVec.1 (posSemidef_laplacian end₁ end₂ hw)).2 v
  have hpos : 0 < v ⬝ᵥ v := by
    have hne : v ⬝ᵥ v ≠ 0 := fun h => hv (dotProduct_self_eq_zero.1 h)
    have hnn : 0 ≤ v ⬝ᵥ v := by
      change 0 ≤ ∑ i, v i * v i
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
    exact lt_of_le_of_ne hnn hne.symm
  have h1 : v ⬝ᵥ ((laplacian end₁ end₂ w) *ᵥ v) = lam * (v ⬝ᵥ v) := by
    rw [hev, dotProduct_smul, smul_eq_mul]
  rw [h1] at hquad
  exact nonneg_of_mul_nonneg_left hquad hpos

/-- The linearized field preserves the zero-sum subspace. -/
private theorem linearizedField_zero_sum {m N : ℕ} {ι : Type*} [DecidableEq ι] [Fintype ι]
    (end₁ end₂ : ι → Fin N) (w : ι → ℝ) (σ : ℝ)
    (f H : (Fin m → ℝ) → (Fin m → ℝ))
    (s : ℝ → Fin m → ℝ) (t : ℝ) (δ : Fin N → Fin m → ℝ)
    (hδ : (∑ i, δ i) = 0) :
    ∑ i, linearizedField end₁ end₂ w σ f H s t δ i = 0 := by
  have hDf : (∑ i, fderiv ℝ f (s t) (δ i)) = 0 := by
    rw [← map_sum, hδ, map_zero]
  have hcol : ∀ j : Fin N,
      (∑ i, (laplacian end₁ end₂ w) i j • fderiv ℝ H (s t) (δ j)) = 0 := by
    intro j
    rw [← Finset.sum_smul, laplacian_col_sum_eq_zero, zero_smul]
  have h2 : (∑ i, σ • ∑ j, (laplacian end₁ end₂ w) i j • fderiv ℝ H (s t) (δ j))
      = 0 := by
    rw [← Finset.smul_sum, Finset.sum_comm]
    simp only [hcol, Finset.sum_const_zero, smul_zero]
  simp only [linearizedField]
  rw [Finset.sum_sub_distrib, hDf, h2, sub_zero]

/-- Cast of `N ≥ 2` to the reals is positive. -/
private theorem natCast_pos_of_two_le {N : ℕ} (hN : 2 ≤ N) : (0 : ℝ) < N := by
  exact_mod_cast (show 0 < N by omega)

/-- The averaging projector onto the constant vectors. It has rank one for `0 < N` and rank zero
for `N = 0`. -/
private noncomputable def constProj (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  (N : ℝ)⁻¹ • Matrix.vecMulVec 1 1

/-- The projector averages coordinates. -/
private theorem constProj_mulVec_eq (N : ℕ) (x : Fin N → ℝ) :
    constProj N *ᵥ x = ((∑ j, x j) / (N : ℝ)) • (1 : Fin N → ℝ) := by
  funext i
  simp only [constProj, Matrix.mulVec, dotProduct, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul, mul_one,
    ← Finset.mul_sum]
  ring

/-- The projector is symmetric. -/
private theorem constProj_transpose (N : ℕ) : (constProj N)ᵀ = constProj N := by
  change ((N : ℝ)⁻¹ • Matrix.vecMulVec (1 : Fin N → ℝ) 1)ᵀ
    = (N : ℝ)⁻¹ • Matrix.vecMulVec 1 1
  rw [Matrix.transpose_smul, Matrix.transpose_vecMulVec]

/-- The projector fixes the constant vector. -/
private theorem constProj_mulVec_one (N : ℕ) (hN : 2 ≤ N) :
    constProj N *ᵥ (1 : Fin N → ℝ) = 1 := by
  have hN0 : (N : ℝ) ≠ 0 := ne_of_gt (natCast_pos_of_two_le hN)
  rw [constProj_mulVec_eq]
  simp only [Pi.one_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, div_self hN0, one_smul]

/-- A division-free variance identity obtained by expanding the squares of `N * v i - ∑ j, v j`. -/
private theorem variance_sum_eq {N : ℕ} (v : Fin N → ℝ) :
    (∑ i, ((N : ℝ) * v i - ∑ j, v j) ^ 2)
      = (N : ℝ) * ((N : ℝ) * (v ⬝ᵥ v) - (∑ i, v i) ^ 2) := by
  set S : ℝ := ∑ i, v i with hS
  have hexpand : ∀ i : Fin N, ((N : ℝ) * v i - S) ^ 2
      = (N : ℝ) ^ 2 * (v i * v i) - (2 * (N : ℝ) * S) * v i + S ^ 2 := by
    intro i; ring
  simp only [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    dotProduct]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← hS]
  ring

/-- Equality in Cauchy–Schwarz against the constants forces a constant vector. -/
private theorem eq_const_of_sum_sq_eq {N : ℕ} (hN : 2 ≤ N) (v : Fin N → ℝ)
    (h : (∑ i, v i) ^ 2 = (N : ℝ) * (v ⬝ᵥ v)) :
    ∀ i, v i = (∑ j, v j) / (N : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := ne_of_gt (natCast_pos_of_two_le hN)
  have hsum0 : (∑ i, ((N : ℝ) * v i - ∑ j, v j) ^ 2) = 0 := by
    rw [variance_sum_eq, h]
    ring
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => sq_nonneg ((N : ℝ) * v i - ∑ j, v j))).1 hsum0
  intro i
  have hi := hterm i (Finset.mem_univ i)
  have h0 : (N : ℝ) * v i - ∑ j, v j = 0 := sq_eq_zero_iff.1 hi
  have hconst : (N : ℝ) * v i = ∑ j, v j := sub_eq_zero.1 h0
  rw [eq_div_iff hN0, mul_comm (v i), hconst]

/-- The shifted Laplacian `L - P` is Hermitian. -/
private theorem shifted_isHermitian {N : ℕ} {ι : Type*} [DecidableEq ι] [Fintype ι]
    (end₁ end₂ : ι → Fin N) (w : ι → ℝ) :
    (laplacian end₁ end₂ w - constProj N).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  change (laplacian end₁ end₂ w - constProj N)ᵀ = _
  rw [Matrix.transpose_sub, laplacian_transpose, constProj_transpose]

/-- The constant vector is a `(-1)`-eigenvector of the shifted Laplacian. -/
private theorem shifted_mulVec_one {N : ℕ} {ι : Type*} [DecidableEq ι] [Fintype ι]
    (hN : 2 ≤ N) (end₁ end₂ : ι → Fin N) (w : ι → ℝ) :
    (laplacian end₁ end₂ w - constProj N) *ᵥ (1 : Fin N → ℝ)
      = -(1 : Fin N → ℝ) := by
  rw [Matrix.sub_mulVec, laplacian_mulVec_one, constProj_mulVec_one N hN, zero_sub]

/-- For nonnegative weights, a unit `(-1)`-eigenvector of the shifted Laplacian is `±` the
normalized constant vector. -/
private theorem shifted_neg_one_eigenvector {N : ℕ} {ι : Type*} [DecidableEq ι]
    [Fintype ι] (hN : 2 ≤ N) (end₁ end₂ : ι → Fin N) (w : ι → ℝ) (hw : 0 ≤ w)
    (v : Fin N → ℝ) (hv1 : v ⬝ᵥ v = 1)
    (hev : (laplacian end₁ end₂ w - constProj N) *ᵥ v = -(1 : ℝ) • v) :
    v = (Real.sqrt (N : ℝ))⁻¹ • 1 ∨ v = -((Real.sqrt (N : ℝ))⁻¹ • 1) := by
  have hNpos : (0 : ℝ) < N := natCast_pos_of_two_le hN
  have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hsqrtN0 : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hNpos)
  have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = N :=
    Real.mul_self_sqrt (le_of_lt hNpos)
  have hinv' : (Real.sqrt (N : ℝ))⁻¹ * (N : ℝ) = Real.sqrt (N : ℝ) := by
    have h := congrArg (fun x => (Real.sqrt (N : ℝ))⁻¹ * x) hsq
    rw [← mul_assoc, inv_mul_cancel₀ hsqrtN0, one_mul] at h
    exact h.symm
  have hinv : (Real.sqrt (N : ℝ))⁻¹ = Real.sqrt (N : ℝ) / (N : ℝ) := by
    rw [eq_div_iff hN0]
    exact hinv'
  have hL : (laplacian end₁ end₂ w) *ᵥ v = constProj N *ᵥ v - v := by
    have h := hev
    rw [Matrix.sub_mulVec, neg_smul, one_smul] at h
    linear_combination h
  have hv1sum : v ⬝ᵥ (1 : Fin N → ℝ) = ∑ i, v i := by simp [dotProduct]
  have hdot : v ⬝ᵥ ((laplacian end₁ end₂ w) *ᵥ v) = (∑ i, v i) ^ 2 / (N : ℝ) - 1 := by
    rw [hL, constProj_mulVec_eq, dotProduct_sub, dotProduct_smul, smul_eq_mul, hv1sum,
      hv1]
    congr 1
    ring
  have hLvnn : 0 ≤ v ⬝ᵥ ((laplacian end₁ end₂ w) *ᵥ v) := by
    simpa [star_trivial] using
      (posSemidef_iff_dotProduct_mulVec.1 (posSemidef_laplacian end₁ end₂ hw)).2 v
  have hvarnn : 0 ≤ (N : ℝ) * (v ⬝ᵥ v) - (∑ i, v i) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := v)
    rw [Finset.card_univ, Fintype.card_fin] at h
    simp only [sq, dotProduct] at h ⊢
    linarith
  rw [hdot] at hLvnn
  have hge : (N : ℝ) ≤ (∑ i, v i) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (∑ i, v i) ^ 2 / (N : ℝ) := by linarith
    rw [le_div_iff₀ hNpos, one_mul] at h1
    exact h1
  have hle : (∑ i, v i) ^ 2 ≤ (N : ℝ) := by
    rw [hv1, mul_one] at hvarnn
    linarith
  have hSq : (∑ i, v i) ^ 2 = (N : ℝ) * (v ⬝ᵥ v) := by
    rw [hv1, mul_one]
    exact le_antisymm hle hge
  have hconst := eq_const_of_sum_sq_eq hN v hSq
  have hSsq : (∑ i, v i) ^ 2 = (Real.sqrt (N : ℝ)) ^ 2 := by
    rw [hSq, hv1, mul_one, Real.sq_sqrt (le_of_lt hNpos)]
  have hvec : v = ((∑ j, v j) / (N : ℝ)) • (1 : Fin N → ℝ) := by
    funext i
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    exact hconst i
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hSsq with hS | hS
  · left
    rw [hvec, hS, ← hinv]
  · right
    rw [hvec, hS, neg_div, ← hinv, neg_smul]

/-- Projection onto a Laplacian eigenvector commutes with the linearized and modal fields. -/
private theorem proj_comm_of_eigenvector {m N : ℕ} {ι : Type*} [DecidableEq ι]
    [Fintype ι] (end₁ end₂ : ι → Fin N) (w : ι → ℝ) (σ : ℝ)
    (f H : (Fin m → ℝ) → (Fin m → ℝ))
    (s : ℝ → Fin m → ℝ) (t : ℝ) (δ : Fin N → Fin m → ℝ)
    (q : Fin N → ℝ) (lam : ℝ)
    (hev : (laplacian end₁ end₂ w) *ᵥ q = lam • q) :
    (fun a => ∑ i, q i * (linearizedField end₁ end₂ w σ f H s t δ) i a)
      = modalField f H s t σ lam (fun a => ∑ i, q i * δ i a) := by
  funext a
  set Df : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := fderiv ℝ f (s t) with hDf
  set DH : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := fderiv ℝ H (s t) with hDH
  set y : Fin m → ℝ := fun a => ∑ i, q i * δ i a with hy
  have hy_sum : y = ∑ i, q i • δ i := by
    funext a
    simp only [hy, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hDf_y : Df y = ∑ i, q i • Df (δ i) := by simp [hy_sum]
  have hDH_y : DH y = ∑ i, q i • DH (δ i) := by simp [hy_sum]
  have hDf_a : Df y a = ∑ i, q i * Df (δ i) a := by
    rw [hDf_y]
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hDH_a : DH y a = ∑ i, q i * DH (δ i) a := by
    rw [hDH_y]
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hLcol : ∀ j : Fin N, (∑ i, q i * (laplacian end₁ end₂ w) i j) = lam * q j := by
    intro j
    have hT := laplacian_transpose end₁ end₂ w
    have h2 : (laplacian end₁ end₂ w)ᵀ *ᵥ q = lam • q := by rw [hT]; exact hev
    have h1 : ((laplacian end₁ end₂ w)ᵀ *ᵥ q) j = lam * q j := by
      have h3 := congrFun h2 j
      simpa [Pi.smul_apply, smul_eq_mul] using h3
    have h4 : ((laplacian end₁ end₂ w)ᵀ *ᵥ q) j
        = ∑ i, q i * (laplacian end₁ end₂ w) i j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact mul_comm _ _
    rw [← h4]
    exact h1
  have hdouble : (∑ i, q i * (σ * ∑ j, (laplacian end₁ end₂ w) i j * DH (δ j) a))
      = σ * ∑ j, (∑ i, q i * (laplacian end₁ end₂ w) i j) * DH (δ j) a := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hdouble2 : (∑ i, q i * (σ * ∑ j, (laplacian end₁ end₂ w) i j * DH (δ j) a))
      = (σ * lam) * DH y a := by
    rw [hdouble]
    have e2 : ∀ j : Fin N, (lam * q j) * DH (δ j) a = lam * (q j * DH (δ j) a) := by
      intro j; ring
    simp only [hLcol, e2, ← Finset.mul_sum, ← hDH_a]
    ring
  have hsplit : (∑ i, q i * (Df (δ i) a - σ * ∑ j, (laplacian end₁ end₂ w) i j
      * DH (δ j) a)) = (∑ i, q i * Df (δ i) a)
      - ∑ i, q i * (σ * ∑ j, (laplacian end₁ end₂ w) i j * DH (δ j) a) := by
    have e3 : ∀ i : Fin N, q i * (Df (δ i) a - σ * ∑ j, (laplacian end₁ end₂ w) i j
        * DH (δ j) a) = q i * Df (δ i) a
        - q i * (σ * ∑ j, (laplacian end₁ end₂ w) i j * DH (δ j) a) := by
      intro i; ring
    simp only [e3, Finset.sum_sub_distrib]
  simp only [linearizedField, modalField, Pi.sub_apply, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul]
  rw [hsplit, hdouble2, ← hDf_a]

open scoped RealInnerProductSpace in
/-- For `2 ≤ N` and nonnegative weights, the Laplacian has an orthonormal eigenbasis containing
`N^{-1/2} 1` with eigenvalue zero, whose other vectors have coordinate sum zero, whose eigenvalues
are all nonnegative, and along which projection commutes with the linearized and modal fields. -/
private theorem eigenbasis_exists {m N : ℕ} {ι : Type*} [DecidableEq ι] [Fintype ι]
    (hN : 2 ≤ N) (end₁ end₂ : ι → Fin N) (w : ι → ℝ) (hw : 0 ≤ w) (σ : ℝ)
    (f H : (Fin m → ℝ) → (Fin m → ℝ)) :
    ∃ (ι₀ : Fin N) (e : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)))
      (lam : Fin N → ℝ),
      ⇑(e ι₀) = (Real.sqrt (N : ℝ))⁻¹ • 1
      ∧ (∀ k, (laplacian end₁ end₂ w) *ᵥ ⇑(e k) = lam k • ⇑(e k))
      ∧ lam ι₀ = 0
      ∧ (∀ k, k ≠ ι₀ → ∑ i, ⇑(e k) i = 0)
      ∧ (∀ k, 0 ≤ lam k)
      ∧ (∀ (s : ℝ → Fin m → ℝ) (t : ℝ) (δ : Fin N → Fin m → ℝ) (k : Fin N),
          (fun a => ∑ i, ⇑(e k) i * (linearizedField end₁ end₂ w σ f H s t δ) i a)
            = modalField f H s t σ (lam k)
                (fun a => ∑ i, ⇑(e k) i * δ i a)) := by
  classical
  have hNpos : (0 : ℝ) < N := natCast_pos_of_two_le hN
  have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hsqrtN0 : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hNpos)
  set ufun : Fin N → ℝ := (Real.sqrt (N : ℝ))⁻¹ • 1 with hufun
  set u : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 ufun with hu
  have hucoe : ⇑u = ufun := rfl
  have hM : (laplacian end₁ end₂ w - constProj N).IsHermitian :=
    shifted_isHermitian end₁ end₂ w
  set e' : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)) :=
    hM.eigenvectorBasis with he'def
  set μ : Fin N → ℝ := hM.eigenvalues with hμdef
  have heig : ∀ k : Fin N,
      (laplacian end₁ end₂ w - constProj N) *ᵥ ⇑(e' k) = (μ k : ℝ) • ⇑(e' k) :=
    fun k => hM.mulVec_eigenvectorBasis k
  have horth : Orthonormal ℝ ⇑e' := e'.orthonormal
  have hunit : ∀ k : Fin N, ⇑(e' k) ⬝ᵥ ⇑(e' k) = 1 := by
    intro k
    have hinner : ⟪e' k, e' k⟫ = 1 := by simp
    have hdp := EuclideanSpace.inner_eq_star_dotProduct (e' k) (e' k)
    rw [hinner, star_trivial] at hdp
    have hcoe : ⇑(e' k) = WithLp.ofLp (e' k) := rfl
    rw [hcoe]
    exact hdp.symm
  have hone_ne : (1 : Fin N → ℝ) ≠ 0 := by
    intro h
    have h2 : (1 : ℝ) = (0 : ℝ) := congrFun h ⟨0, by omega⟩
    exact one_ne_zero h2
  set eL : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] (Fin N → ℝ) :=
    WithLp.linearEquiv 2 ℝ (Fin N → ℝ) with heL
  set bV : Module.Basis (Fin N) ℝ (Fin N → ℝ) := e'.toBasis.map eL with hbV
  have hbV_apply : ∀ k, bV k = ⇑(e' k) := by
    intro k
    simp only [hbV, heL, Module.Basis.map_apply, OrthonormalBasis.coe_toBasis,
      WithLp.coe_linearEquiv]
  have hex : ∃ k : Fin N, μ k = -1 := by
    by_contra hcon
    push Not at hcon
    have hexpand : (1 : Fin N → ℝ) = ∑ k, bV.repr 1 k • bV k := (bV.sum_repr 1).symm
    have hMk : ∀ (k : Fin N) (c : ℝ),
        (laplacian end₁ end₂ w - constProj N) *ᵥ (c • bV k)
          = (c * μ k) • bV k := by
      intro k c
      rw [Matrix.mulVec_smul, hbV_apply k, heig k, ← mul_smul]
    have hM1 : (laplacian end₁ end₂ w - constProj N) *ᵥ (1 : Fin N → ℝ)
        = ∑ k, (bV.repr 1 k * μ k) • bV k := by
      conv_lhs => rw [hexpand]
      rw [← Matrix.mulVecLin_apply, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mulVecLin_apply]
      exact hMk k _
    have h1v : (laplacian end₁ end₂ w - constProj N) *ᵥ (1 : Fin N → ℝ)
        = -(1 : Fin N → ℝ) := shifted_mulVec_one hN end₁ end₂ w
    have heq : (∑ k, (bV.repr 1 k * μ k) • bV k)
        + (∑ k, bV.repr 1 k • bV k) = 0 := by
      rw [← hM1, ← hexpand, h1v, neg_add_cancel]
    have hzero : ∑ k, ((bV.repr 1 k * μ k) + bV.repr 1 k) • bV k = 0 := by
      rw [← Finset.sum_add_distrib] at heq
      simpa [← add_smul] using heq
    have hLI := Fintype.linearIndependent_iff.1 bV.linearIndependent _ hzero
    have hc0 : ∀ k, bV.repr 1 k = 0 := by
      intro k
      have hkk := hLI k
      have hck : bV.repr 1 k * (μ k + 1) = 0 := by linear_combination hkk
      have hne : μ k + 1 ≠ 0 := by
        have hkk' := hcon k
        intro h'
        apply hkk'
        linarith
      exact (mul_eq_zero.1 hck).resolve_right hne
    have h10 : (1 : Fin N → ℝ) = 0 := by
      rw [hexpand]
      simp [hc0]
    exact hone_ne h10
  obtain ⟨ι₀, hι₀⟩ := hex
  have hpm : e' ι₀ = u ∨ e' ι₀ = -u := by
    have hk := heig ι₀
    rw [hι₀] at hk
    have hk' : (laplacian end₁ end₂ w - constProj N) *ᵥ ⇑(e' ι₀)
        = -(1 : ℝ) • ⇑(e' ι₀) := by simpa using hk
    have hcases := shifted_neg_one_eigenvector hN end₁ end₂ w hw ⇑(e' ι₀) (hunit ι₀)
      hk'
    have hofLp : ∀ x y : EuclideanSpace ℝ (Fin N), ⇑x = ⇑y → x = y := by
      intro x y hxy
      exact (WithLp.ext_iff 2).2 hxy
    rcases hcases with hcase | hcase
    · left
      apply hofLp
      rw [hcase, hucoe]
    · right
      apply hofLp
      have hneg : ⇑(-u) = -⇑u := map_neg eL u
      rw [hcase, hneg, hucoe]
  have hpmcoe : ⇑(e' ι₀) = ufun ∨ ⇑(e' ι₀) = -ufun := by
    rcases hpm with h | h
    · left
      rw [h]
    · right
      rw [h]
      have hneg : ⇑(-u) = -⇑u := map_neg eL u
      rw [hneg, hucoe]
  have hsum0 : ∀ k : Fin N, k ≠ ι₀ → ∑ i, ⇑(e' k) i = 0 := by
    intro k hk
    have hortho : ⟪e' k, e' ι₀⟫ = 0 := horth.inner_eq_zero hk
    have hdp := EuclideanSpace.inner_eq_star_dotProduct (e' k) (e' ι₀)
    rw [hortho, star_trivial] at hdp
    have hdp' : (0 : ℝ) = ⇑(e' ι₀) ⬝ᵥ ⇑(e' k) := by
      have h1 : ⇑(e' ι₀) = WithLp.ofLp (e' ι₀) := rfl
      have h2 : ⇑(e' k) = WithLp.ofLp (e' k) := rfl
      rw [h1, h2]
      exact hdp
    have h1sum : (1 : Fin N → ℝ) ⬝ᵥ ⇑(e' k) = ∑ i, ⇑(e' k) i := by
      simp [dotProduct]
    have hsqrtinv0 : (Real.sqrt (N : ℝ))⁻¹ ≠ 0 := inv_ne_zero hsqrtN0
    rcases hpmcoe with hc | hc
    · rw [hc, hufun, smul_dotProduct, h1sum, smul_eq_mul] at hdp'
      exact (mul_eq_zero.1 hdp'.symm).resolve_left hsqrtinv0
    · rw [hc, hufun, ← neg_smul, smul_dotProduct, h1sum, smul_eq_mul] at hdp'
      have hne : (-(Real.sqrt (N : ℝ))⁻¹) ≠ 0 := neg_ne_zero.mpr hsqrtinv0
      exact (mul_eq_zero.1 hdp'.symm).resolve_left hne
  have hne : ∀ k : Fin N, ⇑(e' k) ≠ 0 := by
    intro k hk0
    have h := hunit k
    rw [hk0] at h
    simp at h
  set v : Fin N → EuclideanSpace ℝ (Fin N) := Function.update ⇑e' ι₀ u with hvdef
  have hv_eq : ∀ k, v k = ⇑e' k ∨ v k = -⇑e' k := by
    intro k
    by_cases hk : k = ι₀
    · rw [hk]
      have hup : u = ⇑e' ι₀ ∨ u = -⇑e' ι₀ := by
        rcases hpm with h | h
        · left
          rw [h]
        · right
          rw [h]
          simp
      have huv : v ι₀ = u := Function.update_self ι₀ u ⇑e'
      rcases hup with h | h
      · left
        rw [huv]
        exact h
      · right
        rw [huv]
        exact h
    · left
      rw [hvdef]
      exact Function.update_of_ne hk u ⇑e'
  have hvorth : Orthonormal ℝ v := horth.orthonormal_of_forall_eq_or_eq_neg hv_eq
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    have hsub : Set.range ⇑e' ⊆ Submodule.span ℝ (Set.range v) := by
      intro x hx
      obtain ⟨k, rfl⟩ := hx
      rcases hv_eq k with h | h
      · rw [← h]
        exact Submodule.subset_span ⟨k, rfl⟩
      · have hmem : v k ∈ Submodule.span ℝ (Set.range v) :=
          Submodule.subset_span ⟨k, rfl⟩
        have hneg : -(v k) ∈ Submodule.span ℝ (Set.range v) := neg_mem hmem
        rw [h] at hneg
        simpa using hneg
    have htop := e'.toBasis.span_eq
    rw [OrthonormalBasis.coe_toBasis] at htop
    rw [← htop]
    exact Submodule.span_le.mpr hsub
  set bB : Module.Basis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)) :=
    Module.Basis.mk hvorth.linearIndependent hspan with hbB
  have hbBcoe : ⇑bB = v := by simp only [hbB, Module.Basis.coe_mk]
  set e : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)) :=
    bB.toOrthonormalBasis (by rwa [hbBcoe]) with hedef
  have hecoe : ⇑e = v := by
    simp only [hedef, Module.Basis.coe_toOrthonormalBasis, hbBcoe]
  have heι : e ι₀ = u := by
    rw [hecoe]
    exact Function.update_self ι₀ u ⇑e'
  have heιcoe : ⇑(e ι₀) = ufun := by rw [heι, hucoe]
  have hek_all : ∀ k : Fin N, k ≠ ι₀ → ⇑(e k) = ⇑(e' k) := by
    intro k hk
    have h1 : e k = ⇑e' k := by
      rw [hecoe]
      exact Function.update_of_ne hk u ⇑e'
    rw [h1]
  have hlam0 : Function.update μ ι₀ (0 : ℝ) ι₀ = 0 :=
    Function.update_self ι₀ 0 μ
  have hlamk : ∀ k : Fin N, k ≠ ι₀ → Function.update μ ι₀ (0 : ℝ) k = μ k := by
    intro k hk
    exact Function.update_of_ne hk 0 μ
  have heigL : ∀ k : Fin N, (laplacian end₁ end₂ w) *ᵥ ⇑(e k)
      = (Function.update μ ι₀ 0 k) • ⇑(e k) := by
    intro k
    by_cases hk : k = ι₀
    · rw [hk]
      rw [heιcoe, hlam0, hufun, Matrix.mulVec_smul, laplacian_mulVec_one, smul_zero,
        zero_smul]
    · rw [hek_all k hk, hlamk k hk]
      have hk2 := heig k
      rw [Matrix.sub_mulVec] at hk2
      have hP0 : constProj N *ᵥ ⇑(e' k) = 0 := by
        rw [constProj_mulVec_eq, hsum0 k hk]
        simp
      rw [hP0, sub_zero] at hk2
      exact hk2
  have hcoord : ∀ k : Fin N, k ≠ ι₀ → ∑ i, ⇑(e k) i = 0 := by
    intro k hk
    rw [hek_all k hk]
    exact hsum0 k hk
  have hnn : ∀ k : Fin N, 0 ≤ Function.update μ ι₀ (0 : ℝ) k := by
    intro k
    by_cases hk : k = ι₀
    · rw [hk, hlam0]
    · rw [hlamk k hk]
      have hk2 := heigL k
      rw [hek_all k hk, hlamk k hk] at hk2
      exact eigenvalue_nonneg end₁ end₂ w hw _ _ hk2 (hne k)
  refine ⟨ι₀, e, Function.update μ ι₀ 0, heιcoe, heigL, hlam0, hcoord, hnn, ?_⟩
  intro s t δ k
  exact proj_comm_of_eigenvector end₁ end₂ w σ f H s t δ _ _ (heigL k)

/-- **Synchronous invariance and variational splitting for diffusively coupled oscillators.**
Let $N \ge 2$ identical smooth $m$-dimensional oscillators, with $m \ge 1$ (the source's
positive-dimensional convention; at $m = 0$ the state space is a singleton), internal dynamics
$f$ and coupling function $H$, be coupled through a symmetric graph Laplacian $L$ with
nonnegative weights by $\dot{x}_i = f(x_i) - \sigma \sum_j L_{ij}\, H(x_j)$. Because
$L \mathbf{1} = 0$ (`EndpointMapMultigraph.laplacian_mulVec_one`), the synchronous subspace
$x_1 = \cdots = x_N = s(t)$ is invariant: synchronized states evolve by the single-oscillator
field $f$, and synchronized curves solve the coupled system if and only if $s$ solves
$\dot{s} = f(s)$. The derivative of the coupled field at a synchronized state is the stated
linearized field. Write $V_t$ for the linearized field and $M_{t,\lambda}$ for the modal field. If
$Lv=\lambda v$, then $V_t(v\otimes y)=v\otimes M_{t,\lambda}(y)$ for every $y$. Every eigenvalue is
nonnegative, and $\sum_i\delta_i=0$ implies $\sum_i(V_t\delta)_i=0$. There is a complete orthonormal
eigenbasis $(q_k)$ containing $N^{-1/2}\mathbf 1$ with eigenvalue zero; every other basis vector has
coordinate sum zero. For every $t$, $\delta$ and $k$, projection onto $q_k$ commutes with the
fields: $\sum_i(q_k)_i(V_t\delta)_i=M_{t,\lambda_k}(\sum_i(q_k)_i\delta_i)$, where
$Lq_k=\lambda_k q_k$.

Sources: L. M. Pecora and T. L. Carroll, "Master stability functions for synchronized
coupled systems", _Physical Review Letters_ 80 (1998), no. 10, 2109–2112, Equations (1)–(4),
https://doi.org/10.1103/PhysRevLett.80.2109; A. Arenas, A. Díaz-Guilera, J. Kurths,
Y. Moreno, and C. Zhou, "Synchronization in complex networks", _Physics Reports_ 469 (2008),
no. 3, 93–153, Section 3.1, https://doi.org/10.1016/j.physrep.2008.09.002. -/
public theorem sync_invariance_variational_splitting
    {m N : ℕ} {ι : Type*} [DecidableEq ι] [Fintype ι]
    (hN : 2 ≤ N) (hm : 1 ≤ m)
    (end₁ end₂ : ι → Fin N) (w : ι → ℝ) (hw : 0 ≤ w)
    (σ : ℝ) (f H : (Fin m → ℝ) → (Fin m → ℝ))
    (hf : ContDiff ℝ ∞ f) (hH : ContDiff ℝ ∞ H) :
    (∀ s : Fin m → ℝ, coupledField end₁ end₂ w σ f H (fun _ => s) = fun _ => f s)
      ∧ (∀ (J : Set ℝ) (s : ℝ → Fin m → ℝ),
          IsIntegralCurveOn (fun t _ => s t)
            (fun _ => coupledField end₁ end₂ w σ f H) J
            ↔ IsIntegralCurveOn s (fun _ => f) J)
      ∧ (∀ (s : ℝ → Fin m → ℝ) (t : ℝ) (δ : Fin N → Fin m → ℝ),
          fderiv ℝ (coupledField end₁ end₂ w σ f H) (fun _ => s t) δ
            = linearizedField end₁ end₂ w σ f H s t δ)
      ∧ (∀ (s : ℝ → Fin m → ℝ) (t : ℝ) (lam : ℝ) (v : Fin N → ℝ),
          (laplacian end₁ end₂ w) *ᵥ v = lam • v →
          ∀ y : Fin m → ℝ,
            linearizedField end₁ end₂ w σ f H s t (fun i => v i • y)
              = fun i => v i • modalField f H s t σ lam y)
      ∧ (∀ (lam : ℝ) (v : Fin N → ℝ),
          (laplacian end₁ end₂ w) *ᵥ v = lam • v → v ≠ 0 → 0 ≤ lam)
      ∧ (∀ (s : ℝ → Fin m → ℝ) (t : ℝ) (δ : Fin N → Fin m → ℝ),
          (∑ i, δ i) = 0 →
          ∑ i, linearizedField end₁ end₂ w σ f H s t δ i = 0)
      ∧ (∃ (ι₀ : Fin N) (e : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)))
          (lam : Fin N → ℝ),
          ⇑(e ι₀) = (Real.sqrt (N : ℝ))⁻¹ • 1
          ∧ (∀ k, (laplacian end₁ end₂ w) *ᵥ ⇑(e k) = lam k • ⇑(e k))
          ∧ lam ι₀ = 0
          ∧ (∀ k, k ≠ ι₀ → ∑ i, ⇑(e k) i = 0)
          ∧ (∀ k, 0 ≤ lam k)
          ∧ (∀ (s : ℝ → Fin m → ℝ) (t : ℝ) (δ : Fin N → Fin m → ℝ) (k : Fin N),
              (fun a => ∑ i, ⇑(e k) i * (linearizedField end₁ end₂ w σ f H s t δ) i a)
                = modalField f H s t σ (lam k)
                    (fun a => ∑ i, ⇑(e k) i * δ i a)))
    := by
  have _hm := hm
  exact ⟨sync_static end₁ end₂ w σ f H, sync_dynamic hN end₁ end₂ w σ f H,
    fderiv_coupledField_sync end₁ end₂ w σ f H hf hH,
    linearizedField_modal end₁ end₂ w σ f H,
    eigenvalue_nonneg end₁ end₂ w hw, linearizedField_zero_sum end₁ end₂ w σ f H,
    eigenbasis_exists hN end₁ end₂ w hw σ f H⟩

end WantedExt.Dynamics.DiffusivelyCoupledOscillators
