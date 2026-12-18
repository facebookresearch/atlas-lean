/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Moments.Variance

/-!
# The directed polymer partition function (statement)

The point-to-line and point-to-point partition functions, the normalized partition function
and the quenched Gibbs measure of a lattice directed polymer in an i.i.d. random environment.

## References

* F. Comets, *Directed Polymers in Random Environments*, Lecture Notes in Mathematics 2175,
  Springer, 2017, Chapter 1, §§1.1–1.2, <https://doi.org/10.1007/978-3-319-50487-2>.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace WantedExt.StatisticalMechanics.DirectedPolymerWanted

/-- **Directed polymer partition function and Gibbs measure.** Let `d ≥ 1`, let `μ` be a
probability law on `ℝ` with positive variance whose moment generating function
`∫ e^{β y} dμ(y)` is finite for every real `β`, and put `λ(β) = log ∫ e^{β y} dμ(y)`. An
environment is a realization `ω(i, x)`, `i ≥ 1`, `x ∈ ℤᵈ`, of an i.i.d. family with law `μ`;
the values `ω(0, x)` play no role. The simple symmetric random walk `S` on `ℤᵈ` from `0` takes
`n` independent steps, each uniform among the `2d` unit vectors `±e_j`. Its path law `P₀` on
`n`-step paths is therefore the uniform law on the `(2d)ⁿ` step sequences
`σ : Fin n → Fin d × Bool`, the `k`-th step being `+e_j` when `σ k = (j, true)` and `-e_j`
when `σ k = (j, false)`, and `Sᵢ(σ)` is the sum of the first `i` steps. For a horizon `n`, an
inverse temperature `β ≥ 0` and an environment `ω`, the value is the tuple `(Z, W, G, Zₓ)` of
* the point-to-line partition function `Zₙ(β) = E₀[exp(β ∑_{i=1}^{n} ω(i, Sᵢ))]`,
* the normalized partition function `Wₙ(β) = E₀[exp(∑_{i=1}^{n} (β ω(i, Sᵢ) - λ(β)))]`,
* the quenched Gibbs measure, as the weight
  `G(σ) = exp(β ∑_{i=1}^{n} ω(i, Sᵢ(σ))) P₀(σ) / Zₙ(β)` of each step sequence `σ` (step
  sequences and nearest-neighbour paths from `0` correspond one to one, so this is the weight
  of the path `σ` traces), and
* the point-to-point partition function `Zₙ(β; x) = E₀[exp(β ∑_{i=1}^{n} ω(i, Sᵢ)) 𝟙{Sₙ = x}]`.

For `n = 0` the sums are empty, so `Z₀(β) = W₀(β) = 1`. The source's remark that
`Wₙ(β) = Zₙ(β) / 𝔼[Zₙ(β)]`, with `𝔼` the expectation over the environment, follows from the
i.i.d. hypothesis and is not part of this definition. The hypotheses on `d`, `μ` and `β` set
the source's context and are not used by the formulas; they are named with a leading
underscore.

Source: F. Comets, *Directed Polymers in Random Environments*, Lecture Notes in Mathematics
2175, Springer, 2017, Chapter 1, §§1.1–1.2, cited as the page cites it (the publication was
confirmed from the publisher's page; the text was not read first-hand). -/
public def_wanted directedPolymer (d : ℕ) (_hd : 1 ≤ d) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (_hmgf : ∀ β : ℝ, Integrable (fun y => Real.exp (β * y)) μ)
    (_hvar : 0 < variance id μ) (ω : ℕ → (Fin d → ℤ) → ℝ) (n : ℕ) (β : ℝ) (_hβ : 0 ≤ β) :
    let lam : ℝ := Real.log (∫ y, Real.exp (β * y) ∂μ)
    let P₀ : ℝ := ((2 * d : ℕ) : ℝ)⁻¹ ^ n
    let S : (Fin n → Fin d × Bool) → ℕ → Fin d → ℤ := fun σ i =>
      ∑ k : Fin n, if (k : ℕ) < i then
        Pi.single (σ k).1 (if (σ k).2 then (1 : ℤ) else -1) else 0
    let H : (Fin n → Fin d × Bool) → ℝ := fun σ => ∑ i ∈ Finset.Icc 1 n, ω i (S σ i)
    let Z : ℝ := ∑ σ : Fin n → Fin d × Bool, P₀ * Real.exp (β * H σ)
    {F : ℝ × ℝ × ((Fin n → Fin d × Bool) → ℝ) × ((Fin d → ℤ) → ℝ) //
      F = (Z,
        ∑ σ : Fin n → Fin d × Bool, P₀ * Real.exp (β * H σ - n * lam),
        fun σ => Real.exp (β * H σ) * P₀ / Z,
        fun x => ∑ σ : Fin n → Fin d × Bool,
          P₀ * Real.exp (β * H σ) * (if S σ n = x then 1 else 0))}

end WantedExt.StatisticalMechanics.DirectedPolymerWanted
