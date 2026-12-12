/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic

/-!
# The Adair binding polynomial (statement)

The binding polynomial of a macromolecule with `N` ligand sites under ideal mass action, the
fractions of its ligation states, its mean occupancy and fractional saturation (the Adair
equation), and the stepwise (Klotz) association constants.

## References

* M. I. Stefan and N. Le Novère, "Cooperative binding", *PLoS Computational Biology* 9(6)
  (2013), e1003106, <https://doi.org/10.1371/journal.pcbi.1003106>, sections "The Adair
  Equation" and "The Klotz Equation".
-/

@[expose] public section

namespace WantedExt.Biology.AdairBindingPolynomialWanted

/-- **Adair binding polynomial and fractional saturation.** Let `N ≥ 1` be the number of
ligand sites of a macromolecule and let `β₀, β₁, …, β_N` be its macroscopic (overall,
cumulative) association constants under ideal mass action, with `β₀ = 1`, every `βᵢ ≥ 0` and
`β_N > 0`; `βᵢ` relates the concentration of the species with exactly `i` bound ligands to
`[P] xⁱ`, where `x` is the free ligand concentration. The value is the tuple
`(P, p, ⟨i⟩, Y, K)` of
* the binding polynomial `P(x) = ∑_{i=0}^{N} βᵢ xⁱ`,
* the species fractions `pᵢ(x) = βᵢ xⁱ / P(x)` for `i = 0, …, N`,
* the mean occupancy `⟨i⟩(x) = ∑_{i=0}^{N} i pᵢ(x)`,
* the fractional saturation `Y(x) = ⟨i⟩(x) / N` (the Adair equation), and
* the stepwise (Klotz) association constants `Kᵢ = βᵢ / βᵢ₋₁` for `i ≥ 1`.

The source's quantities are meant for concentrations `x ≥ 0`, indices `0 ≤ i ≤ N`, and, for
`Kᵢ`, indices with `βᵢ₋₁ > 0`; the formulas are evaluated at every real `x` and natural `i`,
and the values outside these ranges carry no meaning (with Lean's `y / 0 = 0` where `P(x) = 0`
or `βᵢ₋₁ = 0`). Lean's `0 ^ 0 = 1` gives `P(0) = 1`. The hypotheses on `N` and `β` set the
source's context and are not used by the formulas; they are named with a leading underscore.

Sources: M. I. Stefan and N. Le Novère, "Cooperative binding", *PLoS Comput. Biol.* 9(6)
(2013), e1003106, "The Adair Equation" (fractional occupancy in terms of the combined
association constants of `i` ligands) and "The Klotz Equation" (stepwise constants). -/
public def_wanted adairBindingPolynomial (N : ℕ) (_hN : 1 ≤ N) (β : ℕ → ℝ) (_hβ₀ : β 0 = 1)
    (_hβ : ∀ i ≤ N, 0 ≤ β i) (_hβN : 0 < β N) :
    let P : ℝ → ℝ := fun x => ∑ i ∈ Finset.range (N + 1), β i * x ^ i
    let p : ℕ → ℝ → ℝ := fun i x => β i * x ^ i / P x
    let mean : ℝ → ℝ := fun x => ∑ i ∈ Finset.range (N + 1), (i : ℝ) * p i x
    {F : (ℝ → ℝ) × (ℕ → ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) × (ℕ → ℝ) //
      F = (P, p, mean, fun x => mean x / N, fun i => β i / β (i - 1))}

end WantedExt.Biology.AdairBindingPolynomialWanted
