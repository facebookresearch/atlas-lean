/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all Domains.Biology.StatisticalGenetics.DominanceGBLUPModel
import Domains.Biology.StatisticalGenetics.GREML
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the additive-and-dominance genomic BLUP model

* Three individuals genotyped at two markers, with minor-allele counts
  `X = [[0, 0], [1, 2], [2, 1]]`: the heterozygosity indicators, the kernels `G` and `D`, a bin
  kernel, and the proportions of variance explained, without covariates and with the intercept.
* Over all markers the kernel is the genetic relationship matrix `GREML.grm`.
* One bin of each kind gives the kernels of all markers, and with `σ_w² = 0` the dominance
  proportion vanishes and the additive one is the GBLUP proportion.
* The model is satisfiable: independent Gaussian vectors on a product space satisfy it, for any
  data meeting its conditions.
* The marker model `g = Q δ + X β + Z γ + ε`, with independent `β ∼ N(0, I σ_u² / m)`,
  `γ ∼ N(0, I σ_w² / m)` and `ε ∼ N(0, I σ_ε²)`, gives `g` the law
  `N(Q δ, G σ_u² + D σ_w² + I σ_ε²)`; so does the model with one bin of each kind.
* `map_eq_map_markerModel` applies to any model with one bin of each kind and any marker model
  with the same variance components.

The Gaussian-law examples use the model module's private lemmas `map_g` and `map_markerModel`,
through `import all`.
-/

namespace DomainsTest.Biology.StatisticalGenetics.DominanceGBLUPModel

open Matrix MeasureTheory ProbabilityTheory MathlibExt.Probability.Statistics.LinearModel
open Domains.Biology.StatisticalGenetics.DominanceGBLUPModel

/-! ### A worked example -/

/-- Minor-allele counts of three individuals at two markers. -/
private noncomputable def X₀ : Matrix (Fin 3) (Fin 2) ℝ := !![0, 0; 1, 2; 2, 1]

example : heterozygosity X₀ = !![0, 0; 1, 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [heterozygosity, X₀]

/-- The additive kernel `G = X Xᵀ / 2`. -/
private theorem kernel_X₀ :
    relationshipKernel X₀ Finset.univ = !![0, 0, 0; 0, 5 / 2, 2; 0, 2, 5 / 2] := by
  ext i i'
  fin_cases i <;> fin_cases i' <;> norm_num [relationshipKernel, X₀, Fin.sum_univ_two]

/-- The dominance kernel `D = Z Zᵀ / 2`. -/
private theorem kernel_heterozygosity_X₀ :
    relationshipKernel (heterozygosity X₀) Finset.univ =
      !![0, 0, 0; 0, 1 / 2, 0; 0, 0, 1 / 2] := by
  ext i i'
  fin_cases i <;> fin_cases i' <;>
    norm_num [relationshipKernel, heterozygosity, X₀, Fin.sum_univ_two]

-- The kernel of a bin holding the first marker alone is `x₀ x₀ᵀ`.
example : relationshipKernel X₀ {0} = !![0, 0, 0; 0, 1, 2; 0, 2, 4] := by
  ext i i'
  fin_cases i <;> fin_cases i' <;> norm_num [relationshipKernel, X₀]

-- Without covariates, `I - H = I`, so the proportions are those of `G` and `D` themselves:
-- `(1/3) (0 + 2 · (5/2) / 4) = 5/12` and `(1/3) (0 + 2 · (1/2) / 4) = 1/12`.
example : additiveProportion (0 : Matrix (Fin 3) (Fin 0) ℝ) X₀ 1 1 1 = 5 / 12 ∧
    dominanceProportion (0 : Matrix (Fin 3) (Fin 0) ℝ) X₀ 1 1 1 = 1 / 12 := by
  have hR : residualMatrix (0 : Matrix (Fin 3) (Fin 0) ℝ) = 1 := by
    simp [residualMatrix]
  simp only [additiveProportion, dominanceProportion, hR, one_mul, mul_one, kernel_X₀,
    kernel_heterozygosity_X₀, Fin.sum_univ_three]
  norm_num

/-- The intercept column. -/
private noncomputable def ones : Matrix (Fin 3) (Fin 1) ℝ := !![1; 1; 1]

/-- With the intercept, `I - H = I - J / 3` centers the kernels. -/
private theorem residualMatrix_ones :
    residualMatrix ones =
      !![2 / 3, -1 / 3, -1 / 3; -1 / 3, 2 / 3, -1 / 3; -1 / 3, -1 / 3, 2 / 3] := by
  have hinv : (onesᵀ * ones)⁻¹ = !![1 / 3] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j
    fin_cases i; fin_cases j
    norm_num [ones, Matrix.mul_apply, Fin.sum_univ_three]
  have hols : olsMatrix ones = !![1 / 3, 1 / 3, 1 / 3] := by
    rw [olsMatrix_eq, hinv]
    ext i j
    fin_cases i; fin_cases j <;> norm_num [ones, Matrix.mul_apply]
  ext i i'
  fin_cases i <;> fin_cases i' <;>
    norm_num [residualMatrix, hols, ones, Matrix.mul_apply, Matrix.one_apply, Matrix.vecMul,
      dotProduct, Fin.sum_univ_three]

-- With the intercept, the adjusted diagonals are `G̃ = (1, 1/2, 1/2)` and
-- `D̃ = (1/9, 5/18, 5/18)`; with `σ_u² = σ_w² = σ_ε² = 1` the proportions are `105/304` and
-- `37/304`.
example : additiveProportion ones X₀ 1 1 1 = 105 / 304 ∧
    dominanceProportion ones X₀ 1 1 1 = 37 / 304 := by
  simp only [additiveProportion, dominanceProportion, residualMatrix_ones, kernel_X₀,
    kernel_heterozygosity_X₀, Fin.sum_univ_three]
  norm_num [Matrix.mul_apply, Fin.sum_univ_three]

/-! ### The genetic relationship matrix -/

-- Over all markers, the relationship kernel is the genetic relationship matrix `X Xᵀ / m` of
-- GREML, entry by entry.
open MathlibExt.Biology.StatisticalGenetics in
example {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) :
    relationshipKernel X Finset.univ = Matrix.of (GREML.grm X) := by
  ext i i'
  simp [relationshipKernel, GREML.grm]

/-! ### One bin, and GBLUP -/

-- With one additive bin, the covariance of `u` is `G σ_u²`, the kernel of all markers.
example {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (varU : ℝ) :
    ∑ k : Unit, (fun _ => varU) k • relationshipKernel X {j | (fun _ => ()) j = k} =
      varU • relationshipKernel X Finset.univ := by
  simp

-- With `σ_w² = 0` the dominance proportion vanishes, and the additive proportion is the GBLUP
-- proportion `(1/n) ∑ᵢ G̃ᵢᵢ σ_u² / (G̃ᵢᵢ σ_u² + σ_ε²)`.
example {n m c : ℕ} (Q : Matrix (Fin n) (Fin c) ℝ) (X : Matrix (Fin n) (Fin m) ℝ)
    (varU varE : ℝ) :
    dominanceProportion Q X varU 0 varE = 0 ∧
      additiveProportion Q X varU 0 varE =
        (∑ i, (residualMatrix Q * relationshipKernel X Finset.univ * residualMatrix Q) i i * varU /
          ((residualMatrix Q * relationshipKernel X Finset.univ * residualMatrix Q) i i * varU +
            varE)) / n := by
  simp [dominanceProportion, additiveProportion]

/-! ### Gaussian laws -/

-- With one bin of each kind, the law is `N(Q δ, G σ_u² + D σ_w² + I σ_ε²)`.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n m c : ℕ}
    {Q : Matrix (Fin n) (Fin c) ℝ} {X : Matrix (Fin n) (Fin m) ℝ} {δ : EuclideanSpace ℝ (Fin c)}
    {varU varW varE : ℝ} {g u w ε : Ω → EuclideanSpace ℝ (Fin n)}
    (h : IsDGBLUPModel P Q X (fun _ => ()) (fun _ => ()) δ (fun _ => varU) (fun _ => varW) varE
      g u w ε) :
    P.map g = multivariateGaussian (toEuclideanLin Q δ)
      (varU • relationshipKernel X Finset.univ +
        varW • relationshipKernel (heterozygosity X) Finset.univ + varE • 1) := by
  simpa using map_g h

-- **The marker model.** With independent marker effects `β ∼ N(0, I σ_u² / m)` and
-- `γ ∼ N(0, I σ_w² / m)` and errors `ε ∼ N(0, I σ_ε²)`, the genotype means
-- `g = Q δ + X β + Z γ + ε` have the law `N(Q δ, G σ_u² + D σ_w² + I σ_ε²)` of the model with
-- one bin of each kind: the mixed model with design `[X Z]` and random effects `(β, γ)`.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n m c : ℕ}
    (Q : Matrix (Fin n) (Fin c) ℝ) (X : Matrix (Fin n) (Fin m) ℝ) (δ : EuclideanSpace ℝ (Fin c))
    {varU varW varE : ℝ} (hU : 0 ≤ varU) (hW : 0 ≤ varW) (hE : 0 ≤ varE)
    (β γ : Ω → EuclideanSpace ℝ (Fin m)) (ε : Ω → EuclideanSpace ℝ (Fin n))
    (hβ : Measurable β) (hγ : Measurable γ) (hε : Measurable ε)
    (hβγ : IndepFun β γ P) (hβγε : IndepFun (fun ω => (β ω, γ ω)) ε P)
    (hβl : P.map β = multivariateGaussian 0 ((varU / m) • 1))
    (hγl : P.map γ = multivariateGaussian 0 ((varW / m) • 1))
    (hεl : P.map ε = multivariateGaussian 0 (varE • 1)) :
    P.map (fun ω => toEuclideanLin Q δ + toEuclideanLin X (β ω) +
        toEuclideanLin (heterozygosity X) (γ ω) + ε ω) =
      multivariateGaussian (toEuclideanLin Q δ)
        (varU • relationshipKernel X Finset.univ +
          varW • relationshipKernel (heterozygosity X) Finset.univ + varE • 1) :=
  map_markerModel Q X δ hU hW hE β γ ε hβ hγ hε hβγ hβγε hβl hγl hεl

-- The production statement: with one bin of each kind, the marker model with the same variance
-- components gives the genotype means the law of the model.
example {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P'] {n m c : ℕ}
    {Q : Matrix (Fin n) (Fin c) ℝ} {X : Matrix (Fin n) (Fin m) ℝ} {δ : EuclideanSpace ℝ (Fin c)}
    {varU varW varE : ℝ} {g u w ε : Ω → EuclideanSpace ℝ (Fin n)}
    (h : IsDGBLUPModel P Q X (fun _ => ()) (fun _ => ()) δ (fun _ => varU) (fun _ => varW) varE
      g u w ε)
    (β γ : Ω' → EuclideanSpace ℝ (Fin m)) (ε' : Ω' → EuclideanSpace ℝ (Fin n))
    (hβ : Measurable β) (hγ : Measurable γ) (hε' : Measurable ε')
    (hβγ : IndepFun β γ P') (hβγε' : IndepFun (fun ω => (β ω, γ ω)) ε' P')
    (hβl : P'.map β = multivariateGaussian 0 ((varU / m) • 1))
    (hγl : P'.map γ = multivariateGaussian 0 ((varW / m) • 1))
    (hε'l : P'.map ε' = multivariateGaussian 0 (varE • 1)) :
    P'.map (fun ω => toEuclideanLin Q δ + toEuclideanLin X (β ω) +
        toEuclideanLin (heterozygosity X) (γ ω) + ε' ω) = P.map g :=
  (map_eq_map_markerModel h β γ ε' hβ hγ hε' hβγ hβγε' hβl hγl hε'l).1

/-! ### Satisfiability -/

-- The hypotheses of `IsDGBLUPModel` are jointly satisfiable for any data meeting its conditions:
-- take the coordinates of a product of the three Gaussian laws, and `g = Q δ + u + w + ε`.
example {n m c : ℕ} {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (Q : Matrix (Fin n) (Fin c) ℝ) (X : Matrix (Fin n) (Fin m) ℝ) (binA : Fin m → κ)
    (binD : Fin m → ι) (δ : EuclideanSpace ℝ (Fin c)) (varA : κ → ℝ) (varD : ι → ℝ) (varE : ℝ)
    (hX : ∀ i j, X i j = 0 ∨ X i j = 1 ∨ X i j = 2) (hQ : ∃ k, ∀ i, Q i k = 1)
    (hA : ∀ k, 0 ≤ varA k) (hD : ∀ l, 0 ≤ varD l) (hE : 0 ≤ varE) :
    IsDGBLUPModel (Measure.pi ![multivariateGaussian 0
          (∑ k, varA k • relationshipKernel X {j | binA j = k}),
        multivariateGaussian 0
          (∑ l, varD l • relationshipKernel (heterozygosity X) {j | binD j = l}),
        multivariateGaussian 0 (varE • (1 : Matrix (Fin n) (Fin n) ℝ))])
      Q X binA binD δ varA varD varE
      (fun ω => toEuclideanLin Q δ + ω 0 + ω 1 + ω 2) (fun ω => ω 0) (fun ω => ω 1)
      (fun ω => ω 2) := by
  set μ : Fin 3 → Measure (EuclideanSpace ℝ (Fin n)) := ![multivariateGaussian 0
          (∑ k, varA k • relationshipKernel X {j | binA j = k}),
        multivariateGaussian 0
          (∑ l, varD l • relationshipKernel (heterozygosity X) {j | binD j = l}),
        multivariateGaussian 0 (varE • (1 : Matrix (Fin n) (Fin n) ℝ))] with hμ
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i => by
    fin_cases i <;>
      exact (inferInstance : IsProbabilityMeasure
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (_ : Matrix (Fin n) (Fin n) ℝ)))
  refine ⟨hX, hQ, hA, hD, hE, fun ω => rfl, measurable_pi_apply 0, measurable_pi_apply 1,
    measurable_pi_apply 2, ?_, ?_, ?_, ?_⟩
  · have h := iIndepFun_pi (μ := μ) (X := fun _ x => x) (fun _ => aemeasurable_id)
    convert h using 1
    funext i ω
    fin_cases i <;> rfl
  · exact (measurePreserving_eval μ 0).map_eq
  · exact (measurePreserving_eval μ 1).map_eq
  · exact (measurePreserving_eval μ 2).map_eq

end DomainsTest.Biology.StatisticalGenetics.DominanceGBLUPModel
