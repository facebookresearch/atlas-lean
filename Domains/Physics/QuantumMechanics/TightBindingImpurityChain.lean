/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tight-binding chain with a single impurity site

The nearest-neighbour tight-binding Hamiltonian on the integer lattice with site energy `E₀`,
hopping amplitude `A > 0`, and impurity shift `F` at the origin acts on all complex amplitude
sequences `ℤ → ℂ` and restricts to a bounded self-adjoint operator on `ℓ²(ℤ)`.

## Main declarations

* `tightBindingHamiltonian`: the linear map `H_F : (ℤ → ℂ) →ₗ[ℂ] (ℤ → ℂ)`.
* `tightBinding_impurityChain`: bounded self-adjoint restriction to `ℓ²(ℤ)` with norm bound
  `‖T - E₀ • 1‖ ≤ 2 * A + |F|`, together with the `F = 0` plane-wave dispersion relation and
  energy band `[E₀ - 2 * A, E₀ + 2 * A]`.

## Sources

* R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume III,
  New Millennium Edition, Sections 13-1, 13-2 and 13-6, Eq. (13.28).
-/

@[expose] public section

namespace Domains.Physics.QuantumMechanics.TightBindingImpurityChain

open Complex Set
open scoped ENNReal InnerProductSpace lp

/-- **Tight-binding chain Hamiltonian with a single impurity site** (Feynman, Leighton and Sands,
*The Feynman Lectures on Physics*, Vol. III, Sections 13-1, 13-2 and 13-6, Eq. (13.28)).

For real site energy `E₀`, hopping amplitude `A` (in the physical model `A > 0`), and impurity
energy shift `F` at site `0`, `tightBindingHamiltonian E₀ A F` is the `ℂ`-linear map
`H_F : (ℤ → ℂ) →ₗ[ℂ] (ℤ → ℂ)` given on every amplitude sequence `a : ℤ → ℂ` and site `n : ℤ` by

`(H_F a) n = (E₀ + F * δ n 0) * a n - A * (a (n + 1) + a (n - 1))`,

where `δ n 0` is `1` for `n = 0` and `0` otherwise. A *formal solution of energy* `E : ℝ` is a
sequence `a : ℤ → ℂ` satisfying `H_F a = (E : ℂ) • a`, and an *eigenvector* is a nonzero formal
solution lying in `ℓ²(ℤ)` (`lp (fun _ : ℤ => ℂ) 2`). With lattice spacing `b > 0`, site `n` sits
at `x_n = n * b`. -/
public def tightBindingHamiltonian (E₀ A F : ℝ) : (ℤ → ℂ) →ₗ[ℂ] (ℤ → ℂ) where
  toFun a n :=
    ((E₀ : ℂ) + (F : ℂ) * (if n = 0 then 1 else 0)) * a n - (A : ℂ) * (a (n + 1) + a (n - 1))
  map_add' a b := by
    ext n
    simp only [Pi.add_apply]
    ring
  map_smul' c a := by
    ext n
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private noncomputable def shift (k : ℤ) : ℓ²(ℤ, ℂ) →ₗᵢ[ℂ] ℓ²(ℤ, ℂ) where
  toFun u := ⟨fun n => u (n + k),
    memℓp_gen ((Equiv.addRight k).summable_iff.mpr ((lp.memℓp u).summable (by norm_num)))⟩
  map_add' _ _ := lp.ext rfl
  map_smul' _ _ := lp.ext rfl
  norm_map' u := by
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    congr 1
    exact (Equiv.addRight k).tsum_eq (fun n => ‖u n‖ ^ (2 : ℝ≥0∞).toReal)

private theorem inner_shift (k : ℤ) (u w : ℓ²(ℤ, ℂ)) :
    ⟪shift k u, w⟫_ℂ = ⟪u, shift (-k) w⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  calc
    ∑' n, ⟪u (n + k), w n⟫_ℂ
        = ∑' n, ⟪u (n + k), w ((n + k) + (-k))⟫_ℂ := by simp
    _ = ∑' n, ⟪u n, w (n + (-k))⟫_ℂ :=
        (Equiv.addRight k).tsum_eq (fun n => ⟪u n, w (n + (-k))⟫_ℂ)

private theorem inner_shift_add (u w : ℓ²(ℤ, ℂ)) :
    ⟪((shift 1).toContinuousLinearMap + (shift (-1)).toContinuousLinearMap) u, w⟫_ℂ =
      ⟪u, ((shift 1).toContinuousLinearMap + (shift (-1)).toContinuousLinearMap) w⟫_ℂ := by
  change ⟪shift 1 u + shift (-1) u, w⟫_ℂ = ⟪u, shift 1 w + shift (-1) w⟫_ℂ
  rw [inner_add_left, inner_add_right, inner_shift 1, inner_shift (-1), neg_neg, add_comm]

private theorem norm_shift_add_le :
    ‖(shift 1).toContinuousLinearMap + (shift (-1)).toContinuousLinearMap‖ ≤ (2 : ℝ) := by
  have h1 : ‖(shift 1).toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun u => by simp [(shift 1).norm_map u])
  have h2 : ‖(shift (-1)).toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun u => by simp [(shift (-1)).norm_map u])
  calc
    ‖(shift 1).toContinuousLinearMap + (shift (-1)).toContinuousLinearMap‖
        ≤ ‖(shift 1).toContinuousLinearMap‖ + ‖(shift (-1)).toContinuousLinearMap‖ :=
          norm_add_le _ _
    _ ≤ 1 + 1 := add_le_add h1 h2
    _ = 2 := by norm_num

private lemma memℓp_impurity (F : ℝ) (u : ℓ²(ℤ, ℂ)) :
    Memℓp (fun n : ℤ => if n = 0 then (F : ℂ) * u 0 else 0) 2 := by
  refine memℓp_gen ?_
  exact summable_of_ne_finset_zero (s := {0}) fun n hn => by
    have hn0 : n ≠ 0 := by simpa using hn
    simp [hn0]

private noncomputable def impurityMap (F : ℝ) : ℓ²(ℤ, ℂ) →ₗ[ℂ] ℓ²(ℤ, ℂ) where
  toFun u := ⟨fun n => if n = 0 then (F : ℂ) * u 0 else 0, memℓp_impurity F u⟩
  map_add' u v := by
    ext n
    change (if n = 0 then (F : ℂ) * (u 0 + v 0) else 0) =
      (if n = 0 then (F : ℂ) * u 0 else 0) + (if n = 0 then (F : ℂ) * v 0 else 0)
    by_cases hn : n = 0
    · simp [hn, mul_add]
    · simp [hn]
  map_smul' c u := by
    ext n
    change (if n = 0 then (F : ℂ) * (c * u 0) else 0) =
      c * (if n = 0 then (F : ℂ) * u 0 else 0)
    by_cases hn : n = 0
    · simp [hn, mul_left_comm]
    · simp [hn]

private noncomputable def impurityCLM (F : ℝ) : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ) :=
  (impurityMap F).mkContinuous |F| fun u => by
    have hnorm : ‖impurityMap F u‖ = |F| * ‖u 0‖ := by
      rw [lp.norm_eq_tsum_rpow (by norm_num)]
      have htsum :
          (∑' n : ℤ, ‖impurityMap F u n‖ ^ (2 : ℝ≥0∞).toReal) =
            ‖(F : ℂ) * u 0‖ ^ (2 : ℝ) := by
        rw [tsum_eq_single (0 : ℤ)]
        · simp [impurityMap]
        · intro n hn
          simp [impurityMap, hn]
      rw [htsum, ENNReal.toReal_ofNat, ← Real.rpow_mul (norm_nonneg _),
        show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one,
        norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by norm_num) u 0) (abs_nonneg F)

private theorem impurityCLM_apply (F : ℝ) (u : ℓ²(ℤ, ℂ)) (n : ℤ) :
    impurityCLM F u n = (F : ℂ) * (if n = 0 then 1 else 0) * u n := by
  change (if n = 0 then (F : ℂ) * u 0 else 0) = _
  by_cases hn : n = 0
  · subst hn; simp
  · simp [hn]

private theorem inner_impurityCLM (F : ℝ) (u w : ℓ²(ℤ, ℂ)) :
    ⟪impurityCLM F u, w⟫_ℂ = ⟪u, impurityCLM F w⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n => ?_
  change ⟪impurityCLM F u n, w n⟫_ℂ = ⟪u n, impurityCLM F w n⟫_ℂ
  rw [impurityCLM_apply, impurityCLM_apply]
  by_cases hn : n = 0
  · subst hn
    simp only [↓reduceIte, mul_one]
    rw [← smul_eq_mul, ← smul_eq_mul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  · simp [hn]

/-- **Properties of the tight-binding chain with a single impurity site** (Feynman, Leighton and
Sands, *The Feynman Lectures on Physics*, Vol. III, Sections 13-1, 13-2 and 13-6, Eq. (13.28)).

Let `E₀ : ℝ` and `A > 0`, and write `H F = tightBindingHamiltonian E₀ A F`. Then:

1. For every real impurity shift `F : ℝ`, `H F` restricts to a bounded self-adjoint operator
   `T : lp (fun _ : ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ => ℂ) 2` such that `⇑(T a) = H F ⇑a` for all
   `a ∈ ℓ²(ℤ)`, `IsSelfAdjoint T`, and `‖T - (E₀ : ℂ) • ContinuousLinearMap.id ℂ _‖ ≤ 2 * A + |F|`;
2. for `F = 0`, every lattice spacing `b > 0`, and every wave number `k : ℝ`, the plane wave
   `n ↦ exp (↑(k * n * b) * Complex.I)` is a formal solution of `H 0` with energy
   `E₀ - 2 * A * Real.cos (k * b)`;
3. for every `b > 0`, the dispersion energies `k ↦ E₀ - 2 * A * Real.cos (k * b)` have range
   exactly the closed band `Icc (E₀ - 2 * A) (E₀ + 2 * A)`. -/
public theorem tightBinding_impurityChain {E₀ A : ℝ} (hA : 0 < A) :
    (∀ F : ℝ, ∃ T : lp (fun _ : ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ => ℂ) 2,
      (∀ a : lp (fun _ : ℤ => ℂ) 2, ⇑(T a) = tightBindingHamiltonian E₀ A F ⇑a) ∧
      IsSelfAdjoint T ∧
      ‖T - (E₀ : ℂ) • ContinuousLinearMap.id ℂ _‖ ≤ 2 * A + |F|) ∧
    (∀ (b k : ℝ), 0 < b →
      tightBindingHamiltonian E₀ A 0 (fun n : ℤ => exp (↑(k * n * b) * Complex.I)) =
        (↑(E₀ - 2 * A * Real.cos (k * b)) : ℂ) •
          fun n : ℤ => exp (↑(k * n * b) * Complex.I)) ∧
    ∀ b : ℝ, 0 < b →
      Set.range (fun k : ℝ => E₀ - 2 * A * Real.cos (k * b)) = Icc (E₀ - 2 * A) (E₀ + 2 * A) := by
  refine ⟨?_, ?_, ?_⟩
  · intro F
    let S : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ) :=
      (shift 1).toContinuousLinearMap + (shift (-1)).toContinuousLinearMap
    let T : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ) :=
      (E₀ : ℂ) • ContinuousLinearMap.id ℂ _ + impurityCLM F - (A : ℂ) • S
    refine ⟨T, ?_, ?_, ?_⟩
    · intro a
      ext n
      change (E₀ : ℂ) * a n + impurityCLM F a n - (A : ℂ) * (a (n + 1) + a (n + (-1))) =
        ((E₀ : ℂ) + (F : ℂ) * (if n = 0 then 1 else 0)) * a n -
          (A : ℂ) * (a (n + 1) + a (n - 1))
      rw [impurityCLM_apply, sub_eq_add_neg n 1]
      ring
    · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro u w
      change ⟪(E₀ : ℂ) • u + impurityCLM F u - (A : ℂ) • S u, w⟫_ℂ =
        ⟪u, (E₀ : ℂ) • w + impurityCLM F w - (A : ℂ) • S w⟫_ℂ
      rw [inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left,
        inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
        Complex.conj_ofReal, Complex.conj_ofReal, inner_impurityCLM, inner_shift_add]
    · have hsub : T - (E₀ : ℂ) • ContinuousLinearMap.id ℂ _ = impurityCLM F - (A : ℂ) • S := by
        dsimp only [T]
        abel
      rw [hsub]
      have himp : ‖impurityCLM F‖ ≤ |F| := LinearMap.mkContinuous_norm_le _ (abs_nonneg F) _
      have hAS : ‖(A : ℂ) • S‖ ≤ 2 * A := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA]
        calc
          A * ‖S‖ ≤ A * 2 := mul_le_mul_of_nonneg_left norm_shift_add_le hA.le
          _ = 2 * A := mul_comm A 2
      calc
        ‖impurityCLM F - (A : ℂ) • S‖
            ≤ ‖impurityCLM F‖ + ‖(A : ℂ) • S‖ := norm_sub_le _ _
        _ ≤ |F| + 2 * A := add_le_add himp hAS
        _ = 2 * A + |F| := add_comm _ _
  · intro b k _
    ext n
    simp only [tightBindingHamiltonian, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
      ofReal_zero, zero_mul, add_zero]
    have hplus :
        exp (↑(k * ↑(n + 1) * b) * Complex.I) =
          exp (↑(k * ↑n * b) * Complex.I) * exp (↑(k * b) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hminus :
        exp (↑(k * ↑(n - 1) * b) * Complex.I) =
          exp (↑(k * ↑n * b) * Complex.I) * exp (-(↑(k * b) * Complex.I)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hcos :
        exp (↑(k * b) * Complex.I) + exp (-(↑(k * b) * Complex.I)) =
          2 * (Real.cos (k * b) : ℂ) := by
      rw [Complex.ofReal_cos, Complex.cos, ← neg_mul]
      ring
    rw [hplus, hminus, ← mul_add, hcos]
    push_cast
    ring
  · intro b hb
    ext y
    constructor
    · rintro ⟨k, rfl⟩
      have hc1 : -1 ≤ Real.cos (k * b) := Real.neg_one_le_cos (k * b)
      have hc2 : Real.cos (k * b) ≤ 1 := Real.cos_le_one (k * b)
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨hlo, hhi⟩
      let t : ℝ := (E₀ - y) / (2 * A)
      have ht1 : -1 ≤ t := (le_div_iff₀ (by linarith)).mpr (by linarith)
      have ht2 : t ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      refine ⟨Real.arccos t / b, ?_⟩
      dsimp only
      rw [div_mul_cancel₀ _ hb.ne', Real.cos_arccos ht1 ht2]
      dsimp only [t]
      field_simp [hA.ne']
      ring

end Domains.Physics.QuantumMechanics.TightBindingImpurityChain
