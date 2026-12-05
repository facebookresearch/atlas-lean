/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space

import MathlibExt.Analysis.InnerProductSpace.BilateralShiftOperator
import MathlibExt.Analysis.InnerProductSpace.LpDiagonalOperator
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
open MathlibExt.Analysis.InnerProductSpace.BilateralShiftOperator
open MathlibExt.Analysis.InnerProductSpace.LpDiagonalOperator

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
def tightBindingHamiltonian (E₀ A F : ℝ) : (ℤ → ℂ) →ₗ[ℂ] (ℤ → ℂ) where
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

/-- **Tight-binding chain with a single impurity site: bounded self-adjointness and free
dispersion** (Feynman, Leighton and Sands, *The Feynman Lectures on Physics*, Vol. III,
Sections 13-1, 13-2 and 13-6, Eq. (13.28)).

For real site energy `E₀` and hopping amplitude `A > 0`, writing
`H F := tightBindingHamiltonian E₀ A F`:

1. for every real impurity shift `F`, `H F` restricts to a bounded self-adjoint operator
   `T : lp (fun _ : ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ => ℂ) 2` such that `⇑(T a) = H F ⇑a` for all
   `a ∈ ℓ²(ℤ)`, `IsSelfAdjoint T`, and `‖T - (E₀ : ℂ) • ContinuousLinearMap.id ℂ _‖ ≤ 2 * A + |F|`;
2. for `F = 0`, every lattice spacing `b > 0`, and every wave number `k : ℝ`, the plane wave
   `n ↦ exp (↑(k * n * b) * Complex.I)` is a formal solution of `H 0` with energy
   `E₀ - 2 * A * Real.cos (k * b)`;
3. for every `b > 0`, the dispersion energies `k ↦ E₀ - 2 * A * Real.cos (k * b)` have range
   exactly the closed band `Icc (E₀ - 2 * A) (E₀ + 2 * A)`. -/
theorem tightBinding_impurityChain {E₀ A : ℝ} (hA : 0 < A) :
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
    let v : ℤ → ℂ := fun n => (F : ℂ) * (if n = 0 then 1 else 0)
    have hv : ∀ n, ‖v n‖ ≤ |F| := fun n => by
      dsimp only [v]
      split_ifs <;> simp
    let D : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ) := diagonalCLM v ⟨|F|, hv⟩
    let S : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ) := bilateralShiftCLM (𝕜 := ℂ)
    let B : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ) := bilateralBackwardCLM (𝕜 := ℂ)
    let T : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ) :=
      (E₀ : ℂ) • ContinuousLinearMap.id ℂ _ + D - (A : ℂ) • (S + B)
    refine ⟨T, ?_, ?_, ?_⟩
    · intro a
      ext n
      change (E₀ : ℂ) * a n + D a n - (A : ℂ) * (S a n + B a n) =
        ((E₀ : ℂ) + (F : ℂ) * (if n = 0 then 1 else 0)) * a n -
          (A : ℂ) * (a (n + 1) + a (n - 1))
      rw [diagonalCLM_apply, bilateralShiftCLM_apply, bilateralBackwardCLM_apply]
      dsimp only [v, bilateralShiftFun, bilateralBackwardFun]
      ring
    · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
      have hD : ContinuousLinearMap.adjoint D = D := by
        rw [← ContinuousLinearMap.star_eq_adjoint]
        exact (isSelfAdjoint_diagonalCLM_iff v ⟨|F|, hv⟩).mpr fun n => by
          dsimp only [v]
          split_ifs <;> simp
      have hSadj : ContinuousLinearMap.adjoint S = B := adjoint_bilateralShiftCLM
      have hBadj : ContinuousLinearMap.adjoint B = S := by
        rw [← hSadj, ContinuousLinearMap.adjoint_adjoint]
      dsimp only [T]
      rw [map_sub, map_add, map_smulₛₗ, map_smulₛₗ, map_add,
        Complex.conj_ofReal, Complex.conj_ofReal, ContinuousLinearMap.adjoint_id,
        hD, hSadj, hBadj, add_comm B S]
    · have hsub : T - (E₀ : ℂ) • ContinuousLinearMap.id ℂ _ = D - (A : ℂ) • (S + B) := by
        dsimp only [T]
        abel
      rw [hsub]
      have hD_norm : ‖D‖ ≤ |F| := norm_diagonalCLM_le v ⟨|F|, hv⟩ (abs_nonneg F) hv
      have hSB_norm : ‖S + B‖ ≤ 2 := by
        calc ‖S + B‖ ≤ ‖S‖ + ‖B‖ := norm_add_le S B
          _ = 1 + 1 := by rw [norm_bilateralShiftCLM, norm_bilateralBackwardCLM]
          _ = 2 := by norm_num
      have hASB_norm : ‖(A : ℂ) • (S + B)‖ ≤ 2 * A := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA]
        calc A * ‖S + B‖ ≤ A * 2 := mul_le_mul_of_nonneg_left hSB_norm hA.le
          _ = 2 * A := mul_comm A 2
      calc ‖D - (A : ℂ) • (S + B)‖
          ≤ ‖D‖ + ‖(A : ℂ) • (S + B)‖ := norm_sub_le _ _
        _ ≤ |F| + 2 * A := add_le_add hD_norm hASB_norm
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
