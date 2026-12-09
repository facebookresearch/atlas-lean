/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Within-host reproduction number with an eclipse phase and virion absorption

`WantedExt.Biology.WithinHostReproductionNumberWanted.field` describes the acute-infection
vector field. `WantedExt.Biology.WithinHostReproductionNumberWanted.newInfections` and
`WantedExt.Biology.WithinHostReproductionNumberWanted.transfers` give its infected-compartment
next-generation decomposition, and `WantedExt.Biology.WithinHostReproductionNumberWanted.jacobian`
is its full linearization at the infection-free state.

## Main results

`WantedExt.Biology.WithinHostReproductionNumberWanted.reproductionNumber_eq_and_growth_iff`
proves the equilibrium, derivative, reproduction-number formula, positive real growth criterion,
and antiviral scaling. The proof computes the transfer inverse and spectrum, and uses the
intermediate value theorem for the infected subsystem's characteristic cubic.

## Reference

A. Gonçalves et al., "Timing of antiviral treatment initiation is critical to reduce
SARS-CoV-2 viral load", CPT: Pharmacometrics & Systems Pharmacology 9 (2020), Methods,
"Model" (Eqs. 1–2) and "Predicting the effects of treatment",
https://doi.org/10.1002/psp4.12543.
-/

@[expose] public section

namespace WantedExt.Biology.WithinHostReproductionNumberWanted

open scoped ENNReal NNReal

open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

/-- The acute-infection vector field on nonnegative states `(T, I₁, I₂, V)`, with
no target-cell proliferation or natural death and with virion absorption on infection. -/
noncomputable def field (β k δ p c : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-β * x 3 * x 0, β * x 3 * x 0 - k * x 1,
    k * x 1 - δ * x 2, p * x 2 - c * x 3 - β * x 3 * x 0]

/-- **New-infection matrix at the infection-free state.** The new-infection matrix of the
next-generation method for `field`, at the infection-free state `(T₀, 0, 0, 0)`, in infected
coordinates `(I₁, I₂, V)`: the derivative there of the new-infection rate `β * V * T`, which
enters `I₁`. Its only nonzero entry is `β * T₀`, in row `I₁` and column `V`. -/
noncomputable def newInfections (β T₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, β * T₀; 0, 0, 0; 0, 0, 0]

/-- **Transfer matrix at the infection-free state.** The transfer matrix of the next-generation
method for `field`, at the infection-free state `(T₀, 0, 0, 0)`, in infected coordinates
`(I₁, I₂, V)`, so that the infected equations of `field` linearized there read
`newInfections β T₀ - transfers β k δ p c T₀`. Its rows are `(k, 0, 0)`, `(-k, δ, 0)` and
`(0, -p, c + β * T₀)`: virion production is a transfer, and free virions are removed at rate
`c + β * T₀`. -/
noncomputable def transfers (β k δ p c T₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![k, 0, 0; -k, δ, 0; 0, -p, c + β * T₀]

/-- The full Jacobian at `(T₀, 0, 0, 0)` in coordinates `(T, I₁, I₂, V)`. -/
noncomputable def jacobian (β k δ p c T₀ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, -β * T₀;
     0, -k, 0, β * T₀;
     0, k, -δ, 0;
     0, 0, p, -(c + β * T₀)]


private theorem transfer_inverse (β k δ p c T₀ : ℝ) (hk : k ≠ 0) (hδ : δ ≠ 0)
    (hq : c + β * T₀ ≠ 0) :
    (transfers β k δ p c T₀)⁻¹ =
      !![1 / k, 0, 0; 1 / δ, 1 / δ, 0;
         p / (δ * (c + β * T₀)), p / (δ * (c + β * T₀)), 1 / (c + β * T₀)] := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [transfers, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    field_simp; ring

private theorem reproduction_formula (β k δ p c T₀ : ℝ) (hk : 0 < k) (hδ : 0 < δ)
    (hq : 0 < c + β * T₀) (hpa : 0 ≤ p * β * T₀) :
    R0 (newInfections β T₀) (transfers β k δ p c T₀) =
      p * β * T₀ / (δ * (c + β * T₀)) := by
  let R : ℝ := p * β * T₀ / (δ * (c + β * T₀))
  have hR : 0 ≤ R := div_nonneg hpa (mul_pos hδ hq).le
  have hK : newInfections β T₀ * (transfers β k δ p c T₀)⁻¹ =
      !![R, R, β * T₀ / (c + β * T₀); 0, 0, 0; 0, 0, 0] := by
    rw [transfer_inverse β k δ p c T₀ hk.ne' hδ.ne' hq.ne']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [newInfections, Matrix.mul_apply, Fin.sum_univ_succ, R] <;> ring
  have hσ : spectrum ℂ ((newInfections β T₀ *
      (transfers β k δ p c T₀)⁻¹).map (algebraMap ℝ ℂ)) = {(R : ℂ), 0} := by
    rw [hK]
    ext z
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly]
    have hd : (Matrix.scalar (Fin 3) z -
        (!![R, R, β * T₀ / (c + β * T₀); 0, 0, 0; 0, 0, 0] :
          Matrix (Fin 3) (Fin 3) ℝ).map (algebraMap ℝ ℂ)).det =
        (z - R) * z * z := by
      simp [Matrix.det_fin_three, Matrix.scalar_apply, Matrix.diagonal, Matrix.map_apply]
    rw [hd]
    simp [mul_eq_zero, sub_eq_zero]
  rw [R0, spectralRadius, quasispectrum_eq_spectrum_union_zero, hσ]
  simp only [Set.insert_union, iSup_insert, iSup_singleton, sup_idem]
  change (↑‖(R : ℂ)‖₊ ⊔ ↑‖(0 : ℂ)‖₊ : ℝ≥0∞).toReal = R
  simp only [nnNorm_zero, ENNReal.coe_zero]
  rw [max_eq_left zero_le, ENNReal.coe_toReal]
  change ‖(R : ℂ)‖ = R
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR]

private theorem jacobian_spectrum (β k δ p c T₀ r : ℝ) :
    (r : ℂ) ∈ spectrum ℂ ((jacobian β k δ p c T₀).map (algebraMap ℝ ℂ)) ↔
      r = 0 ∨ (r + k) * (r + δ) * (r + c + β * T₀) = k * p * β * T₀ := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly]
  have hd : (Matrix.scalar (Fin 4) (r : ℂ) -
      (jacobian β k δ p c T₀).map (algebraMap ℝ ℂ)).det =
      ((r * ((r + k) * (r + δ) * (r + c + β * T₀) - k * p * β * T₀) : ℝ) : ℂ) := by
    have hm : Matrix.scalar (Fin 4) (r : ℂ) -
        (jacobian β k δ p c T₀).map (algebraMap ℝ ℂ) =
        !![(r : ℂ), 0, 0, β * T₀;
           0, r + k, 0, -β * T₀;
           0, -k, r + δ, 0;
           0, 0, -p, r + c + β * T₀] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [jacobian, Matrix.scalar_apply]; ring
    rw [hm, Matrix.det_succ_column_zero]
    norm_num [Fin.sum_univ_succ, Matrix.submatrix, Matrix.det_fin_three]
    exact Or.inl (by ring)
  rw [hd, Complex.ofReal_eq_zero, mul_eq_zero, sub_eq_zero]

private theorem field_derivative (β k δ p c T₀ : ℝ) :
    HasFDerivAt (field β k δ p c)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (jacobian β k δ p c T₀)))
      ![T₀, 0, 0, 0] := by
  let x : Fin 4 → ℝ := ![T₀, 0, 0, 0]
  let d0 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let d1 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  let d2 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  let d3 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 3
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) 0 x
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) 1 x
  have h2 := hasFDerivAt_apply (𝕜 := ℝ) 2 x
  have h3 := hasFDerivAt_apply (𝕜 := ℝ) 3 x
  have hmul := (h3.const_mul β).mul h0
  have ht : HasFDerivAt (fun y : Fin 4 → ℝ =>
      ![-β * y 3 * y 0, β * y 3 * y 0 - k * y 1,
        k * y 1 - δ * y 2, p * y 2 - c * y 3 - β * y 3 * y 0])
      (ContinuousLinearMap.pi ![-((β * x 3) • d0 +
        x 0 • (β • d3)),
        (β * x 3) • d0 + x 0 • (β • d3) -
          k • d1,
        k • d1 - δ • d2,
        p • d2 - c • d3 -
          ((β * x 3) • d0 + x 0 • (β • d3))]) x := by
    apply hasFDerivAt_pi.2
    intro i
    fin_cases i
    · simpa [d0, d1, d2, d3, neg_mul, Pi.mul_def, Pi.sub_def, Pi.neg_def] using hmul.neg
    · simpa [d0, d1, d2, d3, Pi.mul_def, Pi.sub_def, Pi.neg_def] using hmul.sub (h1.const_mul k)
    · simpa [d0, d1, d2, d3, Pi.mul_def, Pi.sub_def, Pi.neg_def] using
        (h1.const_mul k).sub (h2.const_mul δ)
    · simpa [d0, d1, d2, d3, Pi.mul_def, Pi.sub_def, Pi.neg_def] using
        ((h2.const_mul p).sub (h3.const_mul c)).sub hmul
  convert ht using 1
  · ext y i
    fin_cases i <;> simp [field]
  · ext y i
    fin_cases i <;>
      simp [jacobian, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_succ, x, d0, d1, d2, d3] <;> ring

private theorem positive_root_iff (a k δ q p : ℝ) (ha : 0 ≤ a) (hk : 0 < k)
    (hδ : 0 < δ) (hq : 0 < q) (hp : 0 < p) :
    (∃ r : ℝ, 0 < r ∧ (r + k) * (r + δ) * (r + q) = k * p * a) ↔
      δ * q < p * a := by
  constructor
  · rintro ⟨r, hr, he⟩
    have h1 : k * δ < (r + k) * (r + δ) :=
      mul_lt_mul (by linarith) (by linarith) hδ (by linarith)
    have h2 : k * δ * q < (r + k) * (r + δ) * (r + q) :=
      mul_lt_mul h1 (by linarith) hq (by positivity)
    rw [he] at h2
    nlinarith
  · intro h
    let C := k * p * a
    let B := C + 1
    let f : ℝ → ℝ := fun r => (r + k) * (r + δ) * (r + q) - C
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hB : 0 < B := by dsimp [B]; linarith
    have hzero : f 0 < 0 := by dsimp [f, C]; nlinarith
    have hprod : 1 ≤ (B + k) * (B + δ) := by
      have h1 : 1 ≤ B + k := by dsimp [B]; linarith
      have h2 : 1 ≤ B + δ := by dsimp [B]; linarith
      nlinarith
    have hlarge : 0 < f B := by
      have hle : B + q ≤ (B + k) * (B + δ) * (B + q) :=
        le_mul_of_one_le_left (by linarith) hprod
      dsimp [f]
      dsimp [B] at hle ⊢
      linarith
    have hf : Continuous f := by dsimp [f]; fun_prop
    obtain ⟨r, hr, he⟩ := intermediate_value_Icc hB.le hf.continuousOn
      (show 0 ∈ Set.Icc (f 0) (f B) from ⟨hzero.le, hlarge.le⟩)
    refine ⟨r, ?_, ?_⟩
    · have hn : r ≠ 0 := by intro heq; subst r; linarith
      exact lt_of_le_of_ne hr.1 hn.symm
    · dsimp [f, C] at he
      linarith

/-- **Within-host reproduction number with an eclipse phase and virion absorption.**
For positive infection, eclipse exit, productive-cell death, virion production and clearance
rates and nonnegative `T₀`, the infection-free state is an equilibrium with Jacobian
`jacobian β k δ p c T₀`. Its cell-based next-generation reproduction number is
`p * β * T₀ / (δ * (c + β * T₀))`; the eclipse rate cancels because eclipse-phase cells
have no death term. The full linearization has a positive real eigenvalue exactly when
this reproduction number exceeds one. Blocking production with effectiveness `ε ∈ [0, 1]`
multiplies it by `1 - ε`, including complete blockade and `T₀ = 0`.

The infected subsystem is `newInfections β T₀ - transfers β k δ p c T₀`;
its complex spectral growth criterion is the specialization of
`NextGenerationMatrix.exists_re_pos_iff_one_lt_R0`. The positive real eigenvalue clause
below also records the real growth mode for this model. The target-cell direction is neutral.

Source: A. Gonçalves et al., "Timing of antiviral treatment initiation is critical to reduce
SARS-CoV-2 viral load", CPT: Pharmacometrics & Systems Pharmacology 9 (2020), Methods,
"Model" (Eqs. 1–2) and "Predicting the effects of treatment",
https://doi.org/10.1002/psp4.12543. -/
public theorem reproductionNumber_eq_and_growth_iff
    (β k δ p c T₀ : ℝ) (hβ : 0 < β) (hk : 0 < k) (hδ : 0 < δ)
    (hp : 0 < p) (hc : 0 < c) (hT₀ : 0 ≤ T₀) :
    field β k δ p c ![T₀, 0, 0, 0] = 0 ∧
    HasFDerivAt (field β k δ p c)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (jacobian β k δ p c T₀)))
      ![T₀, 0, 0, 0] ∧
    R0 (newInfections β T₀) (transfers β k δ p c T₀) =
      p * β * T₀ / (δ * (c + β * T₀)) ∧
    ((∃ r : ℝ, 0 < r ∧
      (r : ℂ) ∈ spectrum ℂ ((jacobian β k δ p c T₀).map (algebraMap ℝ ℂ))) ↔
      1 < R0 (newInfections β T₀) (transfers β k δ p c T₀)) ∧
    ∀ ε : ℝ, ε ∈ Set.Icc 0 1 →
      R0 (newInfections β T₀) (transfers β k δ ((1 - ε) * p) c T₀) =
        (1 - ε) * R0 (newInfections β T₀) (transfers β k δ p c T₀)
    := by
  have ha : 0 ≤ β * T₀ := mul_nonneg hβ.le hT₀
  have hq : 0 < c + β * T₀ := add_pos_of_pos_of_nonneg hc ha
  have hpa : 0 ≤ p * β * T₀ := mul_nonneg (mul_nonneg hp.le hβ.le) hT₀
  have hformula := reproduction_formula β k δ p c T₀ hk hδ hq hpa
  refine ⟨?_, field_derivative β k δ p c T₀, hformula, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [field]
  · rw [hformula, one_lt_div (mul_pos hδ hq)]
    have hg : (∃ r : ℝ, 0 < r ∧
        (r + k) * (r + δ) * (r + c + β * T₀) = k * p * β * T₀) ↔
        δ * (c + β * T₀) < p * β * T₀ := by
      simpa [mul_assoc, add_assoc] using positive_root_iff (β * T₀) k δ
        (c + β * T₀) p ha hk hδ hq hp
    constructor
    · rintro ⟨r, hr, hs⟩
      rcases (jacobian_spectrum β k δ p c T₀ r).1 hs with he | he
      · exact (hr.ne' he).elim
      · exact hg.1 ⟨r, hr, he⟩
    · intro h
      obtain ⟨r, hr, he⟩ := hg.2 h
      exact ⟨r, hr, (jacobian_spectrum β k δ p c T₀ r).2 (Or.inr he)⟩
  · intro ε hε
    rw [reproduction_formula β k δ ((1 - ε) * p) c T₀ hk hδ hq
      (mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.2 hε.2) hp.le) hβ.le) hT₀),
      hformula]
    ring


end WantedExt.Biology.WithinHostReproductionNumberWanted
