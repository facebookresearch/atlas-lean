/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Cslib.Probability.PMF
public import MathlibExt.Computability.Complexity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

namespace Cslib.Crypto.SparseErrorLPN

open scoped ENNReal

abbrev Transcript (p ℓ n : ℕ) :=
  Matrix (Fin ℓ) (Fin n) (ZMod p) × (Fin n → ZMod p)

/-- The mass of one sparse error coordinate; the uniform branch includes zero. -/
noncomputable def errorMass (p ℓ : ℕ) (δ : ℝ) (x : ZMod p) : ℝ≥0∞ :=
  (if x = 0 then 1 - ENNReal.ofReal ((ℓ : ℝ) ^ (-δ)) else 0) +
    ENNReal.ofReal ((ℓ : ℝ) ^ (-δ)) * (p : ℝ≥0∞)⁻¹

/-- Independent uniform matrix and secret sampling, followed by independent noise. -/
noncomputable def realExperiment (p ℓ n : ℕ) (hp : p.Prime)
    (ν : PMF (Fin n → ZMod p)) : PMF (Transcript p ℓ n) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  exact (Cslib.Probability.PMF.uniformOfFintype
    (Matrix (Fin ℓ) (Fin n) (ZMod p))).bind fun A =>
      (Cslib.Probability.PMF.uniformOfFintype (Fin ℓ → ZMod p)).bind fun s =>
        ν.map fun e => (A, Matrix.vecMul s A + e)

/-- The joint uniform pair consisting of the matrix and an independent output vector. -/
noncomputable def idealExperiment (p ℓ n : ℕ) (hp : p.Prime) :
    PMF (Transcript p ℓ n) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  exact Cslib.Probability.PMF.uniformOfFintype (Transcript p ℓ n)

/-- Unary dimension headers, then the modulus, matrix rows, and output in fixed-width bits. -/
def encodeTranscript (p bitLength ℓ n : ℕ) (t : Transcript p ℓ n) : List Bool :=
  let bits := fun x : ℕ => List.ofFn fun i : Fin bitLength => x.testBit i.val
  List.replicate ℓ true ++ [false] ++ List.replicate n true ++ [false] ++
    List.replicate bitLength true ++ [false] ++ bits p ++
    (List.ofFn fun i : Fin ℓ =>
      (List.ofFn fun j : Fin n => bits (t.1 i j).val).flatten).flatten ++
    (List.ofFn fun j : Fin n => bits (t.2 j).val).flatten

/-- Run a bitstring distinguisher with independently sampled fair coin bits. -/
noncomputable def distinguish (p bitLength ℓ n m : ℕ)
    (D : List Bool × List Bool → Bool) (μ : PMF (Transcript p ℓ n)) : PMF Bool :=
  μ.bind fun t =>
    (Cslib.Probability.PMF.uniformOfFintype (Fin m → Bool)).map fun r =>
      D (encodeTranscript p bitLength ℓ n t, List.ofFn r)

/-- **Sparse-error LPN over large prime fields.** For a λ-bit prime p, dimension ℓ,
polynomially many samples n, and 0 < δ < 1, the pairs (A, sA + e) and (A, u) are
computationally indistinguishable. The matrix A, secret s, and comparison vector u are
uniform; errors are independent of A and s and have independent coordinates with law
(1 - ℓ^(-δ)) times a point mass at zero plus ℓ^(-δ) times uniform on all of ZMod p.
In particular, the uniform branch permits zero and arbitrary field magnitudes.

This asymptotic formulation indexes the experiments by dimension ℓ = k + 1. The security
parameter λ(k) = bitLength k tends to infinity. Dimension is polynomially bounded in λ by
`hdim`, and λ is polynomially bounded in dimension by `hpoly`; n = samples.eval ℓ is
therefore also polynomially bounded in λ. It uses uniform randomized polynomial-time
distinguishers on the explicit transcript encoding, with any polynomial number of independent
fair coin bits. Negligibility is expressed with respect to ℓ; the two polynomial bounds make
this equivalent to negligibility in λ, and bound distinguisher running time polynomially in λ.
The wanted declaration records the hardness assumption, without proving it.

Source: Aayush Jain, Huijia Lin, and Amit Sahai, *Indistinguishability Obfuscation from
Well-Founded Assumptions*, STOC 2021, IACR ePrint 2020/1003, arXiv:2008.09317. -/
theorem_wanted sparseErrorLPN (p bitLength : ℕ → ℕ)
    (samples bitsBound dimBound : Polynomial ℕ)
    (hp : ∀ k, (p k).Prime) (hbitLength : ∀ k, 2 ≤ bitLength k)
    (hbits : ∀ k, 2 ^ (bitLength k - 1) ≤ p k ∧ p k < 2 ^ bitLength k)
    (hlarge : Filter.Tendsto bitLength Filter.atTop Filter.atTop)
    (hpoly : ∀ k, bitLength k ≤ bitsBound.eval (k + 1))
    (hdim : ∀ k, k + 1 ≤ dimBound.eval (bitLength k))
    (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (ν : (k : ℕ) → PMF (Fin (samples.eval (k + 1)) → ZMod (p k)))
    (hν : ∀ k e, ν k e = ∏ i, errorMass (p k) (k + 1) δ (e i)) :
    ∀ (coins : Polynomial ℕ) (D : List Bool × List Bool → Bool),
      MetaMathlibExt.ComplexityTheory.IsPolyTime D →
      ∀ c : ℕ, ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
        |((distinguish (p k) (bitLength k) (k + 1) (samples.eval (k + 1))
            (coins.eval (k + 1)) D
            (realExperiment (p k) (k + 1) (samples.eval (k + 1)) (hp k) (ν k))) true).toReal -
          ((distinguish (p k) (bitLength k) (k + 1) (samples.eval (k + 1))
            (coins.eval (k + 1)) D
            (idealExperiment (p k) (k + 1) (samples.eval (k + 1)) (hp k))) true).toReal| ≤
          1 / ((k + 1 : ℕ) : ℝ) ^ c

end Cslib.Crypto.SparseErrorLPN

end
