/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.PearsonAitkenLawleySelectionDefs

/-!
# Selected covariance blocks

## Main results

`covariance_response_selected`
proves both covariance blocks for a linear response after normalized selection on the regressors.
The proof uses preservation of residual independence and law, then covariance bilinearity.

## References

* A. C. Aitken, "Note on selection from a multivariate normal population",
  Proc. Edinburgh Math. Soc. (2) 4 (1935), 106–110, p. 109, equation (7)
  (received and read in 1934), https://doi.org/10.1017/S0013091500008063.
* D. N. Lawley, "A note on Karl Pearson's selection formulae",
  Proc. R. Soc. Edinburgh A 62 (1944), 28–30 (cited as 1943),
  https://doi.org/10.1017/S0080454100006385.
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.SelectedCovarianceBlocks

open MeasureTheory ProbabilityTheory Matrix
open WantedExt.Biology.StatisticalGenetics.PearsonAitkenLawleySelectionWanted
open scoped ENNReal

/-- **Selected covariance blocks under linear regression selection.** Let `μ` be a probability
measure, let the measurable vectors `X` and `E` be independent under `μ`, and suppose every
coordinate of `E` is square-integrable under `μ`. For `Y = response a B X E = a + B X + E`,
select by a measurable density `w(X)` of integral one, giving `ν = selectedMeasure μ X w`.
If every coordinate of `X` is square-integrable under `ν`, then
`Cov_ν(X_i, Y_j) = ∑ k, Cov_ν(X_i, X_k) B_jk` and
`Cov_ν(Y_i, Y_j) = ∑ k, ∑ l, B_ik Cov_ν(X_k, X_l) B_jl + Cov_μ(E_i, E_j)`.

Sources: A. C. Aitken, "Note on selection from a multivariate normal population",
Proc. Edinburgh Math. Soc. (2) 4 (1935), 106–110, p. 109, equation (7)
(received and read in 1934), https://doi.org/10.1017/S0013091500008063;
D. N. Lawley, "A note on Karl Pearson's selection formulae",
Proc. R. Soc. Edinburgh A 62 (1944), 28–30 (cited as 1943),
https://doi.org/10.1017/S0080454100006385. -/
public theorem covariance_response_selected {Ω : Type*} [MeasurableSpace Ω]
    {p q : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Fin p → ℝ) (E : Ω → Fin q → ℝ)
    (a : Fin q → ℝ) (B : Matrix (Fin q) (Fin p) ℝ)
    (w : (Fin p → ℝ) → ℝ≥0∞)
    (hX : Measurable X) (hE : Measurable E) (hind : IndepFun X E μ)
    (hE2 : ∀ j : Fin q, MemLp (fun ω => E ω j) 2 μ)
    (hw : Measurable w) (hnorm : ∫⁻ ω, w (X ω) ∂μ = 1)
    (hX2 : ∀ i : Fin p, MemLp (fun ω => X ω i) 2 (selectedMeasure μ X w)) :
    let ν := selectedMeasure μ X w
    (∀ (i : Fin p) (j : Fin q),
      covariance (fun ω => X ω i) (fun ω => response a B X E ω j) ν =
        ∑ k : Fin p, covariance (fun ω => X ω i) (fun ω => X ω k) ν * B j k) ∧
    (∀ (i j : Fin q),
      covariance (fun ω => response a B X E ω i) (fun ω => response a B X E ω j) ν =
        (∑ k : Fin p, ∑ l : Fin p,
          B i k * covariance (fun ω => X ω k) (fun ω => X ω l) ν * B j l) +
        covariance (fun ω => E ω i) (fun ω => E ω j) μ) := by
  let ν := selectedMeasure μ X w
  let : IsProbabilityMeasure ν := ⟨by
    simpa [ν, selectedMeasure, withDensity_apply _ MeasurableSet.univ] using hnorm⟩
  obtain ⟨hindν, hmap⟩ := indepFun_and_map_residual_selected μ X E w hX hE hw hind hnorm
  have hEν : ∀ j : Fin q, MemLp (fun ω => E ω j) 2 ν := by
    intro j
    have h : MemLp (fun e : Fin q → ℝ => e j) 2 (ν.map E) := by
      rw [hmap]
      exact (memLp_map_measure_iff (measurable_pi_apply j).aestronglyMeasurable
        hE.aemeasurable).2 (hE2 j)
    exact h.comp_of_map hE.aemeasurable
  have hcovE (i j : Fin q) :
      covariance (fun ω => E ω i) (fun ω => E ω j) ν =
        covariance (fun ω => E ω i) (fun ω => E ω j) μ := by
    rw [← covariance_map_fun (measurable_pi_apply i).aestronglyMeasurable
      (measurable_pi_apply j).aestronglyMeasurable hE.aemeasurable, hmap,
      covariance_map_fun (measurable_pi_apply i).aestronglyMeasurable
        (measurable_pi_apply j).aestronglyMeasurable hE.aemeasurable]
  let L : Fin q → Ω → ℝ := fun j ω => ∑ k : Fin p, B j k * X ω k
  have hterm (j : Fin q) (k : Fin p) : MemLp (fun ω => B j k * X ω k) 2 ν :=
    (hX2 k).const_mul (B j k)
  have hL (j : Fin q) : MemLp (L j) 2 ν := by
    convert memLp_finsetSum' Finset.univ (fun k _ => hterm j k) using 1
    funext ω
    simp only [L, Finset.sum_apply]
  have hXE (i : Fin p) (j : Fin q) :
      covariance (fun ω => X ω i) (fun ω => E ω j) ν = 0 :=
    (hindν.comp (measurable_pi_apply i) (measurable_pi_apply j)).covariance_eq_zero
      (hX2 i) (hEν j)
  have hLE (i j : Fin q) : covariance (L i) (fun ω => E ω j) ν = 0 := by
    rw [covariance_fun_sum_left (hterm i) (hEν j)]
    simp only [covariance_const_mul_left, hXE, mul_zero, Finset.sum_const_zero]
  have hresp (j : Fin q) : (fun ω => response a B X E ω j) =
      (fun ω => a j + L j ω) + (fun ω => E ω j) := by
    funext ω
    simp only [response, Pi.add_apply, Matrix.mulVec, dotProduct, L]
  have hA (j : Fin q) : MemLp (fun ω => a j + L j ω) 2 ν :=
    (memLp_const (a j)).add (hL j)
  constructor
  · intro i j
    rw [hresp j, covariance_add_right (hX2 i) (hA j) (hEν j),
      covariance_const_add_right ((hL j).integrable (by simp)), hXE, add_zero,
      covariance_fun_sum_right (hterm j) (hX2 i)]
    simp_rw [covariance_const_mul_right]
    simp only [ν, mul_comm]
  · intro i j
    rw [hresp i, hresp j, covariance_add_left (hA i) (hEν i) ((hA j).add (hEν j)),
      covariance_add_right (hA i) (hA j) (hEν j),
      covariance_add_right (hEν i) (hA j) (hEν j),
      covariance_const_add_left ((hL i).integrable (by simp)),
      covariance_const_add_right ((hL j).integrable (by simp)),
      covariance_const_add_left ((hL i).integrable (by simp)),
      covariance_const_add_right ((hL j).integrable (by simp)), hLE,
      covariance_comm (fun ω => E ω i) (L j), hLE, hcovE, add_zero, zero_add]
    rw [covariance_fun_sum_fun_sum (hterm i) (hterm j)]
    simp_rw [covariance_const_mul_left, covariance_const_mul_right]
    simp only [ν, mul_comm, mul_left_comm]

end Domains.Biology.StatisticalGenetics.SelectedCovarianceBlocks
