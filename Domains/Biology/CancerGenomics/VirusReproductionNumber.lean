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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Virus reproduction through normal and tumour cells

With positive biological parameters and nonnegative cell populations and tumour immunity,
the basic reproduction number splits into normal-cell and tumour-cell contributions.
For positive normal-cell population, their ratio measures tumour specificity.

Source: K. J. Mahasa, A. Eladdadi, L. de Pillis and R. Ouifki,
"Oncolytic potency and reduced virus tumor-specificity in oncolytic virotherapy.
A mathematical modelling approach", PLoS ONE 12 (2017), e0184347,
Equations (3)–(5) and (11) and S1 Text, Proposition 1,
https://doi.org/10.1371/journal.pone.0184347; the next-generation method of P. van den
Driessche and J. Watmough, Mathematical Biosciences 180 (2002), 29–48.
-/

@[expose] public section

namespace Domains.Biology.VirusReproductionNumber

open MathlibExt.Biology.Epidemiology

private theorem outer_spectralRadius (u v : Fin 3 → ℂ) (r : ℝ) (hr : 0 ≤ r)
    (huv : u ⬝ᵥ v = (r : ℂ)) :
    (spectralRadius ℂ (Matrix.vecMulVec u v)).toReal = r := by
  have hs : spectrum ℂ (Matrix.vecMulVec u v) = {0, (r : ℂ)} := by
    ext z
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_vecMulVec,
      Polynomial.IsRoot]
    simp only [Fintype.card_fin, huv, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_smul, smul_eq_mul, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    rw [show z ^ 3 - (r : ℂ) * z ^ (3 - 1) = z ^ 2 * (z - r) by ring]
    simp only [mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]
  rw [spectralRadius_eq_of_unital, hs, iSup_insert, iSup_singleton]
  simp [abs_of_nonneg hr]

/-- **Virus reproduction number split between tumour and normal cells.** Consider the
oncolytic-virus model of Mahasa et al. at a virus-free state (`N_I = T_I = V = Y_V = 0`) with
uninfected normal cells `NS`, uninfected tumour cells `TS` and tumour immunity `YT`. On the
infected compartments `(N_I, T_I, V)`, the Jacobians of the new infections and of the other
transfers of Eqs. (3)–(5) are
`F = !![0, 0, βN NS; 0, 0, βT TS; 0, 0, 0]` and
`V = !![lambdaN, 0, 0; 0, lambdaT + γT YT / (h + YT), 0; -(bN lambdaN), -(bT lambdaT), ω]`:
virions infect normal and tumour cells at rates `βN NS` and `βT TS`, infected normal cells are
removed at rate `lambdaN` and produce virions at rate `bN lambdaN`, infected tumour cells are
removed at rate `lambdaT + γT YT / (h + YT)` and produce virions at rate `bT lambdaT`, and free
virus is cleared at rate `ω`. With all parameters positive and `NS, TS, YT ≥ 0`, the basic
reproduction number `R₀ = ρ(F V⁻¹)` (`NextGenerationMatrix.R0`) is `R₀ = R₀ᴺ + R₀ᵀ`, the expected
offspring of one virion through normal and through tumour cells, with
`R₀ᴺ = bN βN NS / ω` and
`R₀ᵀ = bT βT TS / ω * (lambdaT (YT + h) / (lambdaT (YT + h) + γT YT))`. When `NS > 0`, `R₀ᴺ > 0`
and the ratio `R₀ᵀ / R₀ᴺ`, which measures tumour specificity, is
`(bT βT TS / (bN βN NS)) * (lambdaT (YT + h) / (lambdaT (YT + h) + γT YT))`.

Source: K. J. Mahasa, A. Eladdadi, L. de Pillis and R. Ouifki,
"Oncolytic potency and reduced virus tumor-specificity in oncolytic virotherapy.
A mathematical modelling approach", PLoS ONE 12 (2017), e0184347,
Equations (3)–(5) and (11) and S1 Text, Proposition 1,
https://doi.org/10.1371/journal.pone.0184347; the next-generation method of P. van den
Driessche and J. Watmough, Mathematical Biosciences 180 (2002), 29–48. -/
public theorem reproductionNumber_split
    (bN βN lambdaN bT βT lambdaT γT h ω NS TS YT : ℝ)
    (hbN : 0 < bN) (hβN : 0 < βN) (hlambdaN : 0 < lambdaN)
    (hbT : 0 < bT) (hβT : 0 < βT) (hlambdaT : 0 < lambdaT)
    (hγT : 0 < γT) (hh : 0 < h) (hω : 0 < ω)
    (hNS : 0 ≤ NS) (hTS : 0 ≤ TS) (hYT : 0 ≤ YT) :
    let R0N := bN * βN * NS / ω
    let R0T := bT * βT * TS / ω * (lambdaT * (YT + h) / (lambdaT * (YT + h) + γT * YT))
    NextGenerationMatrix.R0
        !![0, 0, βN * NS; 0, 0, βT * TS; 0, 0, 0]
        !![lambdaN, 0, 0; 0, lambdaT + γT * YT / (h + YT), 0;
          -(bN * lambdaN), -(bT * lambdaT), ω] = R0N + R0T ∧
      (0 < NS → 0 < R0N ∧
        R0T / R0N = (bT * βT * TS / (bN * βN * NS)) *
          (lambdaT * (YT + h) / (lambdaT * (YT + h) + γT * YT)))
    := by
  dsimp only
  let d := lambdaT + γT * YT / (h + YT)
  have hhYT : 0 < h + YT := add_pos_of_pos_of_nonneg hh hYT
  have hd : 0 < d := add_pos_of_pos_of_nonneg hlambdaT
    (div_nonneg (mul_nonneg hγT.le hYT) hhYT.le)
  have hinv :
      (!![lambdaN, 0, 0; 0, d, 0; -(bN * lambdaN), -(bT * lambdaT), ω])⁻¹ =
        !![1 / lambdaN, 0, 0; 0, 1 / d, 0;
          bN / ω, bT * lambdaT / (ω * d), 1 / ω] := by
    apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ] <;>
      field_simp [hlambdaN.ne', hd.ne', hω.ne'] <;> ring
  let u : Fin 3 → ℂ := ![((βN * NS : ℝ) : ℂ), ((βT * TS : ℝ) : ℂ), 0]
  let v : Fin 3 → ℂ := ![((bN / ω : ℝ) : ℂ),
    ((bT * lambdaT / (ω * d) : ℝ) : ℂ), ((1 / ω : ℝ) : ℂ)]
  have hK :
      ((!![0, 0, βN * NS; 0, 0, βT * TS; 0, 0, 0] *
        (!![lambdaN, 0, 0; 0, d, 0; -(bN * lambdaN), -(bT * lambdaT), ω])⁻¹).map
          (algebraMap ℝ ℂ)) = Matrix.vecMulVec u v := by
    rw [hinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.map_apply, Matrix.vecMulVec, u, v]
  let r := βN * NS * (bN / ω) + βT * TS * (bT * lambdaT / (ω * d))
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have huv : u ⬝ᵥ v = (r : ℂ) := by
    simp [dotProduct, Fin.sum_univ_succ, u, v, r]
  have hden : 0 < lambdaT * (YT + h) + γT * YT :=
    add_pos_of_pos_of_nonneg (mul_pos hlambdaT (by simpa [add_comm] using hhYT))
      (mul_nonneg hγT.le hYT)
  have hr_split : r = bN * βN * NS / ω + bT * βT * TS / ω *
      (lambdaT * (YT + h) / (lambdaT * (YT + h) + γT * YT)) := by
    dsimp [r, d]
    field_simp [hω.ne', hhYT.ne', hden.ne']
    ring
  constructor
  · change (spectralRadius ℂ _).toReal = _
    rw [hK, outer_spectralRadius u v r hr huv, hr_split]
  · intro hNSpos
    have hnormal : 0 < bN * βN * NS / ω := by positivity
    refine ⟨hnormal, ?_⟩
    field_simp [hω.ne', hbN.ne', hβN.ne', hNSpos.ne']

end Domains.Biology.VirusReproductionNumber
