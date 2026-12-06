/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Virus reproduction through normal and tumour cells -/

@[expose] public section

namespace WantedExt.Biology.VirusReproductionNumberWanted

open MathlibExt.Biology.Epidemiology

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
public theorem_wanted reproductionNumber_split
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

end WantedExt.Biology.VirusReproductionNumberWanted
