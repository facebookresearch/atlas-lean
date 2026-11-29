/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Diffusion.TwoLocusSelection
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Tests for the two-locus Wright–Fisher diffusion with selection

The four components of the drift are the formulas of the page, and on the simplex those of
He, Dai, Beaumont and Yu (2020, Eq. 2), which write `x₃ + x₄` and `x₂ + x₄` for `1 - p_A` and
`1 - p_B`. Each column of `σ` has nonzero entries only in the rows of its two haplotypes, with
opposite signs; the entries at the uniform point and at a boundary point. At a vertex (one
haplotype fixed) `σ`, `Σ` and the drift vanish. Without selection the drift is the recombination
drift of `twoLocusGenerator`, and in general the drift minus the selection drift is `2 N` times the
per-generation change under `recombine r` (`twoLocusGenerator_X`), read off the generator identity
of the main theorem. At a point with a negative frequency `σ σᵀ ≠ Σ`, so the nonnegativity
hypothesis is needed.
-/

@[expose] public section

namespace DomainsTest.Biology.PopulationGenetics.Diffusion.TwoLocusSelection

open MvPolynomial Matrix
open MathlibExt.Biology.PopulationGenetics.Linkage
open MathlibExt.Biology.PopulationGenetics.TwoLocusCoalescent
open Domains.Biology.PopulationGenetics.Diffusion.TwoLocusSelection
open Domains.Biology.PopulationGenetics.Diffusion.TwoLocusSelection.HaplotypePair

/-- There are six pairs of distinct haplotypes, one per column of `σ`. -/
example : Fintype.card HaplotypePair = 6 := rfl

/-! ### The drift -/

/-- The four components of the drift, as the page writes them, for all real `x` and parameters,
with `p_A = x₁ + x₂`, `p_B = x₁ + x₃`, `η_A`, `η_B` and `D = x₁ x₄ - x₂ x₃`. -/
example (αA αB hA hB ρ : ℝ) (x : Bool × Bool → ℝ) :
    let pA := x (true, true) + x (true, false)
    let pB := x (true, true) + x (false, true)
    let ηA := pA * hA + (1 - pA) * (1 - hA)
    let ηB := pB * hB + (1 - pB) * (1 - hB)
    let D := x (true, true) * x (false, false) - x (true, false) * x (false, true)
    drift αA αB hA hB ρ x (true, true) =
        αA * x (true, true) * (1 - pA) * ηA + αB * x (true, true) * (1 - pB) * ηB - ρ / 2 * D ∧
      drift αA αB hA hB ρ x (true, false) =
        αA * x (true, false) * (1 - pA) * ηA - αB * x (true, false) * pB * ηB + ρ / 2 * D ∧
      drift αA αB hA hB ρ x (false, true) =
        -αA * x (false, true) * pA * ηA + αB * x (false, true) * (1 - pB) * ηB + ρ / 2 * D ∧
      drift αA αB hA hB ρ x (false, false) =
        -αA * x (false, false) * pA * ηA - αB * x (false, false) * pB * ηB - ρ / 2 * D := by
  intro pA pB ηA ηB D
  simp only [drift, selectionDrift, alleleFreqFst, alleleFreqSnd, linkageDiseq, Fintype.sum_bool,
    pA, pB, ηA, ηB, D]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num <;> ring

/-- On the simplex the drift is the source's Eq. 2, written with `x₃ + x₄` and `x₂ + x₄`. -/
example (αA αB hA hB ρ x₁ x₂ x₃ x₄ : ℝ) (hx : x₁ + x₂ + x₃ + x₄ = 1) :
    let x : Bool × Bool → ℝ := fun g => if g.1 then (if g.2 then x₁ else x₂) else
      (if g.2 then x₃ else x₄)
    drift αA αB hA hB ρ x (true, true) =
        αA * x₁ * (x₃ + x₄) * ((x₁ + x₂) * hA + (x₃ + x₄) * (1 - hA)) +
          αB * x₁ * (x₂ + x₄) * ((x₁ + x₃) * hB + (x₂ + x₄) * (1 - hB)) -
          ρ / 2 * (x₁ * x₄ - x₂ * x₃) ∧
      drift αA αB hA hB ρ x (true, false) =
        αA * x₂ * (x₃ + x₄) * ((x₁ + x₂) * hA + (x₃ + x₄) * (1 - hA)) -
          αB * x₂ * (x₁ + x₃) * ((x₁ + x₃) * hB + (x₂ + x₄) * (1 - hB)) +
          ρ / 2 * (x₁ * x₄ - x₂ * x₃) ∧
      drift αA αB hA hB ρ x (false, true) =
        -αA * x₃ * (x₁ + x₂) * ((x₁ + x₂) * hA + (x₃ + x₄) * (1 - hA)) +
          αB * x₃ * (x₂ + x₄) * ((x₁ + x₃) * hB + (x₂ + x₄) * (1 - hB)) +
          ρ / 2 * (x₁ * x₄ - x₂ * x₃) ∧
      drift αA αB hA hB ρ x (false, false) =
        -αA * x₄ * (x₁ + x₂) * ((x₁ + x₂) * hA + (x₃ + x₄) * (1 - hA)) -
          αB * x₄ * (x₁ + x₃) * ((x₁ + x₃) * hB + (x₂ + x₄) * (1 - hB)) -
          ρ / 2 * (x₁ * x₄ - x₂ * x₃) := by
  intro x
  obtain rfl : x₄ = 1 - x₁ - x₂ - x₃ := by linarith
  simp only [x, drift, selectionDrift, alleleFreqFst, alleleFreqSnd, linkageDiseq,
    Fintype.sum_bool]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num <;> ring

/-- Without selection the drift is the recombination drift of the neutral generator: `μ_g` is
`twoLocusGenerator ρ 0` applied to the coordinate `x_g`. -/
example (hA hB ρ : ℝ) (x : Bool × Bool → ℝ) (g : Bool × Bool) :
    drift 0 0 hA hB ρ x g = eval x (twoLocusGenerator ρ 0 (X g)) := by
  rcases g with ⟨_ | _, _ | _⟩ <;>
    simp [drift, selectionDrift, twoLocusGenerator, diseqPoly, linkageDiseq, pderiv_X,
      Pi.single_apply, Fintype.sum_prod_type]

/-- The generator identity of the main theorem, applied with `s = σ(x)` to a coordinate `x_g`:
the drift minus the selection drift is `2 N` times the per-generation change of `x_g` under one
generation of random mating with recombination fraction `r`, when `ρ = 4 N r`. -/
example (αA αB hA hB N r : ℝ) {x : Bool × Bool → ℝ} (hx0 : ∀ g, 0 ≤ x g) (hx : ∑ g, x g = 1)
    (g : Bool × Bool) :
    drift αA αB hA hB (4 * N * r) x g - selectionDrift αA αB hA hB x g =
      2 * N * (recombine r x g - x g) := by
  have h := (diffusionCoeff_mul_transpose_and_generator αA αB hA hB (4 * N * r) hx0 hx).2.2.1
    HaplotypePair (diffusionCoeff x)
    (diffusionCoeff_mul_transpose_and_generator αA αB hA hB (4 * N * r) hx0 hx).1 (X g)
  rw [← twoLocusGenerator_X hx rfl g]
  simp only [pderiv_X, Pi.single_apply, apply_ite (eval x), apply_ite (pderiv _), map_one,
    map_zero, Derivation.map_one_eq_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, ite_self, Finset.sum_const_zero, add_zero] at h
  linarith

/-! ### The diffusion coefficient -/

/-- The column of `{1, 2}` has `√(x₁ x₂)` in row `1`, `-√(x₁ x₂)` in row `2` and `0` in rows
`3` and `4`, for every `x`. -/
example (x : Bool × Bool → ℝ) :
    diffusionCoeff x (true, true) p12 = Real.sqrt (x (true, true) * x (true, false)) ∧
      diffusionCoeff x (true, false) p12 = -Real.sqrt (x (true, true) * x (true, false)) ∧
      diffusionCoeff x (false, true) p12 = 0 ∧ diffusionCoeff x (false, false) p12 = 0 := by
  simp [diffusionCoeff, HaplotypePair.fst, HaplotypePair.snd]

/-- The column of `{3, 4}` moves mass between haplotypes `3` and `4` only. -/
example (x : Bool × Bool → ℝ) :
    diffusionCoeff x (false, false) p34 = -diffusionCoeff x (false, true) p34 ∧
      diffusionCoeff x (true, true) p34 = 0 ∧ diffusionCoeff x (true, false) p34 = 0 := by
  simp [diffusionCoeff, HaplotypePair.fst, HaplotypePair.snd]

/-- The uniform point. -/
noncomputable abbrev uniform : Bool × Bool → ℝ := fun _ => 1 / 4

theorem uniform_nonneg : ∀ g, 0 ≤ uniform g := fun _ => by norm_num

theorem sum_uniform : ∑ g, uniform g = 1 := by
  rw [sum_four]; norm_num

/-- At the uniform point every nonzero entry of `σ` is `±1/4`. -/
example : diffusionCoeff uniform (true, true) p14 = 1 / 4 ∧
    diffusionCoeff uniform (false, false) p14 = -(1 / 4) := by
  simp [diffusionCoeff, HaplotypePair.fst, HaplotypePair.snd]

/-- At the uniform point there is a `4 × 3` square root of `Σ`, and every increment keeps the
frequencies summing to `1`. -/
example : (∃ ν : Matrix (Bool × Bool) (Fin 3) ℝ,
      ν * νᵀ = diagonal uniform - vecMulVec uniform uniform) ∧
    ∑ g, (uniform g + drift 1 2 (1 / 2) 0 3 uniform g * 5 +
      (diffusionCoeff uniform *ᵥ fun _ => 1) g) = 1 :=
  ⟨(diffusionCoeff_mul_transpose_and_generator 1 2 (1 / 2) 0 3 uniform_nonneg sum_uniform).2.1,
    (diffusionCoeff_mul_transpose_and_generator 1 2 (1 / 2) 0 3 uniform_nonneg
      sum_uniform).2.2.2.2.2.2 5 _⟩

/-- On the boundary face `x₃ = x₄ = 0` (allele `A₁` fixed), `σ` is finite there: the column of
`{1, 2}` has entries `±1/2` and the column of `{1, 3}` is `0`. -/
example :
    let x : Bool × Bool → ℝ := fun g => if g.1 then 1 / 2 else 0
    diffusionCoeff x (true, true) p12 = 1 / 2 ∧ diffusionCoeff x (true, true) p13 = 0 ∧
      diffusionCoeff x * (diffusionCoeff x)ᵀ = diagonal x - vecMulVec x x := by
  intro x
  refine ⟨by simp [x, diffusionCoeff, HaplotypePair.fst, HaplotypePair.snd],
    by simp [x, diffusionCoeff, HaplotypePair.fst, HaplotypePair.snd], ?_⟩
  refine (diffusionCoeff_mul_transpose_and_generator 0 0 0 0 0 (fun g => ?_) ?_).1
  · simp only [x]; split_ifs <;> norm_num
  · rw [sum_four]; norm_num [x]

/-! ### Degenerate points -/

/-- At a vertex, haplotype `1` fixed, `σ`, `Σ` and the drift all vanish. -/
example (αA αB hA hB ρ : ℝ) :
    let e : Bool × Bool → ℝ := fun g => if g = (true, true) then 1 else 0
    diffusionCoeff e = 0 ∧ diagonal e - vecMulVec e e = 0 ∧ ∀ g, drift αA αB hA hB ρ e g = 0 := by
  intro e
  refine ⟨?_, ?_, ?_⟩
  · ext g k
    cases k <;> simp [e, diffusionCoeff, HaplotypePair.fst, HaplotypePair.snd]
  · ext g h
    rcases g with ⟨_ | _, _ | _⟩ <;> rcases h with ⟨_ | _, _ | _⟩ <;>
      simp [e, vecMulVec_apply]
  · intro g
    rcases g with ⟨_ | _, _ | _⟩ <;>
      simp [e, drift, selectionDrift, alleleFreqFst, alleleFreqSnd, linkageDiseq]

/-- The nonnegativity hypothesis is needed: at `x = (2, -1, 0, 0)`, whose entries sum to `1`,
`σ σᵀ` and `Σ` differ in the entry `(1, 2)`, which is `0` for `σ σᵀ` (as `√(-2) = 0`) and
`-x₁ x₂ = 2` for `Σ`. -/
example :
    let x : Bool × Bool → ℝ := fun g =>
      if g = (true, true) then 2 else if g = (true, false) then -1 else 0
    (∑ g, x g = 1) ∧ diffusionCoeff x * (diffusionCoeff x)ᵀ ≠ diagonal x - vecMulVec x x := by
  intro x
  refine ⟨by rw [sum_four]; norm_num [x], fun h => ?_⟩
  have h12 := congrFun (congrFun h (true, true)) (true, false)
  have hneg : Real.sqrt (-2) = 0 := Real.sqrt_eq_zero'.2 (by norm_num)
  simp only [Matrix.mul_apply, transpose_apply, HaplotypePair.sum_univ, diffusionCoeff, of_apply,
    HaplotypePair.fst, HaplotypePair.snd, Matrix.sub_apply, diagonal_apply, vecMulVec_apply] at h12
  norm_num [x, hneg] at h12

end DomainsTest.Biology.PopulationGenetics.Diffusion.TwoLocusSelection
