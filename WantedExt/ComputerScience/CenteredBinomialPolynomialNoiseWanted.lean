/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.PublicKey.Lattice.CenteredBinomial
public import Mathlib.Probability.HasLaw

/-!
# Union bound for centered-binomial polynomial noise

A wanted tail bound for the coefficients of a vector of polynomials sampled from the
centered binomial distribution and reduced modulo a modulus without wraparound.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Cslib.Crypto.PublicKey.Lattice

/-- **Union bound for centered-binomial polynomial noise.** On a probability space, let `X`
be the independent integer coefficients of `k` polynomials with `n` coefficients each, all
with law `centeredBinomial η`, where `η` is positive. Let `x` be their reductions modulo `q`.
If `2η < q`, then for every real `t ≥ 0`, the probability that some centered coefficient
strictly exceeds `t` in absolute value is at most `kn` times the single-coefficient tail,
which is at most `2kn exp(-t²/η)`. Almost surely, all centered lifts equal the original
sampled integers and all their absolute values are at most `η`; the latter is the
coefficient sup-norm bound. The centered representative uses the interval `(-q/2, q/2]`.
The finite coefficient-array formulation also allows an empty array. `HasLaw` supplies the
almost-everywhere measurability of each coefficient.

This is the union bound and Hoeffding consequence of the centered-binomial sampler in
Roberto Avanzi et al., *CRYSTALS-Kyber: Algorithm Specifications And Supporting
Documentation (version 3.02)*, 4 August 2021, §1.1, “Modular reductions” (p. 4) and
“Sampling from a binomial distribution,” Algorithm 2 (p. 7). -/
public theorem_wanted centeredBinomial_polynomial_noise_tail {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (η : ℕ+)
    {k n q : ℕ} (X : Ω → Fin k → Fin n → ℤ)
    (h_indep : iIndepFun (fun ij : Fin k × Fin n => fun ω => X ω ij.1 ij.2) P)
    (h_law : ∀ (i : Fin k) (j : Fin n),
      HasLaw (fun ω => X ω i j) (centeredBinomial η).toMeasure P)
    (h_noWrap : 2 * (η : ℕ) < q) (t : ℝ) (h_t : 0 ≤ t) :
    let x : Ω → Fin k → Fin n → ZMod q := fun ω i j => (X ω i j : ZMod q)
    let tail : ℝ≥0∞ := (centeredBinomial η).toMeasure {z : ℤ | t < |(z : ℝ)|}
    (P {ω | ∃ (i : Fin k) (j : Fin n), t < |((x ω i j).valMinAbs : ℝ)|} ≤
      (k : ℝ≥0∞) * (n : ℝ≥0∞) * tail) ∧
    ((k : ℝ≥0∞) * (n : ℝ≥0∞) * tail ≤
      ENNReal.ofReal (2 * (k : ℝ) * (n : ℝ) * Real.exp (-(t ^ 2) / (η : ℝ)))) ∧
    (∀ᵐ ω ∂P, ∀ (i : Fin k) (j : Fin n), (x ω i j).valMinAbs = X ω i j) ∧
    (∀ᵐ ω ∂P, ∀ (i : Fin k) (j : Fin n), |((x ω i j).valMinAbs : ℝ)| ≤ (η : ℝ))

end Cslib.Crypto.PublicKey.Lattice
