/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.SplittingTree

/-!
# The allelic frequency spectrum of a supercritical splitting tree: definitions

For the splitting tree with neutral Poissonian mutations of
`Domains.Biology.PopulationGenetics.SplittingTree`, with the lifetime law `PV`, the birth rate `b`
and the mutation rate `θ` (the source's `θ`, named `ν` there), this file defines the survival event
and the constants `c_k` of the almost sure limit of the allelic frequency spectrum.

## Main definitions

* `Survives ω`: the population never goes extinct, `N_t ≠ 0` for every `t ≥ 0`.
* `spectrumConstant W θ k`: the constant
  `c_k = ∫_0^∞ θ e^{-θ a} W_θ(a)⁻² (1 - 1 / W_θ(a))^(k - 1) da`, with `W_θ` the clonal scale
  function (`SplittingTree.clonalScale`).

## References

* B. Henry, *Approximation of the allelic frequency spectrum in general supercritical branching
  populations*, Stochastic Process. Appl. 132 (2021), 192–225,
  <https://doi.org/10.1016/j.spa.2020.10.008>; read as the preprint arXiv:1701.07281v1 (January
  2017), whose numbering is used: Section 2, Lemma 2.2, Theorems 2.4 and 2.5, and Eq. (2.13).
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.SplittingTreeFrequencySpectrum

open MeasureTheory Set
open Domains.Biology.PopulationGenetics.SplittingTree

/-- The population **never goes extinct**: some individual is alive at every time `t ≥ 0`.

Source: Henry (2021), Section 2 (the event `NonEx`). -/
def Survives (ω : Sample) : Prop :=
  ∀ t : ℝ, 0 ≤ t → popSize ω t ≠ 0

/-- The **constant** `c_k = ∫_0^∞ θ e^{-θ a} W_θ(a)⁻² (1 - 1 / W_θ(a))^(k - 1) da` of the almost
sure limit of the allelic frequency spectrum, where `W_θ = clonalScale W θ` is the scale function
of the clonal splitting tree.

Source: Henry (2021), Section 2, Eq. (2.13), with the square on `W_θ(a)` that its expectation
formula (2.11) carries. -/
noncomputable def spectrumConstant (W : ℝ → ℝ) (θ : ℝ) (k : ℕ) : ℝ :=
  ∫ a in Ioi (0 : ℝ), θ * Real.exp (-(θ * a)) / clonalScale W θ a ^ 2 *
    (1 - 1 / clonalScale W θ a) ^ (k - 1)

end Domains.Biology.PopulationGenetics.SplittingTreeFrequencySpectrum
