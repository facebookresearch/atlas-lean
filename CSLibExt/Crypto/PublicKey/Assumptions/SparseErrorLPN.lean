/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Probability.PMF
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic

/-!
# Sparse-error learning parity with noise over prime fields

The transcripts, sparse error law, real and ideal experiments, transcript encoding and
distinguisher run of the sparse-error LPN assumption of Jain, Lin and Sahai over a prime field
`ZMod p`, with dimension `ℓ` and `n` samples.

Source: A. Jain, H. Lin and A. Sahai, *Indistinguishability Obfuscation from Well-Founded
Assumptions*, STOC 2021, IACR ePrint 2020/1003, arXiv:2008.09317, Definition 2.3.
-/

@[expose] public section

namespace Cslib.Crypto.SparseErrorLPN

open scoped ENNReal

/-- An LPN transcript over `ZMod p`: an `ℓ × n` matrix and a length-`n` output vector. -/
abbrev Transcript (p ℓ n : ℕ) :=
  Matrix (Fin ℓ) (Fin n) (ZMod p) × (Fin n → ZMod p)

/-- The mass of one sparse error coordinate at `x`, with rate `r = ℓ^(-δ)`: `1 - r + r / p` at
`x = 0` and `r / p` elsewhere. It is the law `(1 - r)` times a point mass at zero plus `r` times
uniform on `ZMod p`, so the uniform branch also puts mass on zero. -/
noncomputable def errorMass (p ℓ : ℕ) (δ : ℝ) (x : ZMod p) : ℝ≥0∞ :=
  (if x = 0 then 1 - ENNReal.ofReal ((ℓ : ℝ) ^ (-δ)) else 0) +
    ENNReal.ofReal ((ℓ : ℝ) ^ (-δ)) * (p : ℝ≥0∞)⁻¹

/-- The real experiment: the law of `(A, sA + e)` for a uniform `ℓ × n` matrix `A` over
`ZMod p`, an independent uniform secret `s`, and an error `e` with the supplied vector law `ν`,
independent of `A` and `s`. The coordinates of `e` need not be independent. -/
noncomputable def realExperiment (p ℓ n : ℕ) (hp : p.Prime)
    (ν : PMF (Fin n → ZMod p)) : PMF (Transcript p ℓ n) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  exact (Cslib.Probability.PMF.uniformOfFintype
    (Matrix (Fin ℓ) (Fin n) (ZMod p))).bind fun A =>
      (Cslib.Probability.PMF.uniformOfFintype (Fin ℓ → ZMod p)).bind fun s =>
        ν.map fun e => (A, Matrix.vecMul s A + e)

/-- The ideal experiment: the uniform law on pairs `(A, u)` of an `ℓ × n` matrix `A` and an
independent length-`n` vector `u` over `ZMod p`. -/
noncomputable def idealExperiment (p ℓ n : ℕ) (hp : p.Prime) :
    PMF (Transcript p ℓ n) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  exact Cslib.Probability.PMF.uniformOfFintype (Transcript p ℓ n)

/-- The bit encoding of a transcript: three unary headers, for `ℓ`, `n` and the bit width, each
a run of `true` closed by `false`; then the modulus `p`, the matrix entries row by row, and the
output vector, each value in `bitLength` bits, least significant bit first. -/
def encodeTranscript (p bitLength ℓ n : ℕ) (t : Transcript p ℓ n) : List Bool :=
  let bits := fun x : ℕ => List.ofFn fun i : Fin bitLength => x.testBit i.val
  List.replicate ℓ true ++ [false] ++ List.replicate n true ++ [false] ++
    List.replicate bitLength true ++ [false] ++ bits p ++
    (List.ofFn fun i : Fin ℓ =>
      (List.ofFn fun j : Fin n => bits (t.1 i j).val).flatten).flatten ++
    (List.ofFn fun j : Fin n => bits (t.2 j).val).flatten

/-- The output law of a distinguisher `D`: the law of `D (encodeTranscript t, r)` for a
transcript `t` drawn from `μ` and an independent uniform `m`-bit string `r`. -/
noncomputable def distinguish (p bitLength ℓ n m : ℕ)
    (D : List Bool × List Bool → Bool) (μ : PMF (Transcript p ℓ n)) : PMF Bool :=
  μ.bind fun t =>
    (Cslib.Probability.PMF.uniformOfFintype (Fin m → Bool)).map fun r =>
      D (encodeTranscript p bitLength ℓ n t, List.ofFn r)

end Cslib.Crypto.SparseErrorLPN
