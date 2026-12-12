/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.Asymptotic
public import CSLibExt.Crypto.Lattice.SmoothingParameter
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.Algebra.Module.ZLattice.FirstAndLastMinimum

/-! # Smoothing parameter bounds from the last successive minimum -/

namespace Cslib.Crypto.SmoothingParameter

set_option autoImplicit false

open Filter
open scoped Asymptotics Topology

/-- **Smoothing parameter bound from the last successive minimum.** For a full-rank lattice
`L` in a real inner-product space of positive finite dimension `n`, and any `ε > 0`,
`η_ε(L) ≤ √(log(2n(1 + 1/ε))/π) · λ_n(L)`. The width convention is
`ρ_s(x) = exp(-π ‖x‖² / s²)`; `η_ε` uses the nonzero dual vectors at width `1/s`, and
`λ_n` is `ZLattice.lastMinimum`.

Source: D. Micciancio and O. Regev, *Worst-Case to Average-Case Reductions Based on Gaussian
Measures*, SIAM Journal on Computing 37(1), 2007, Lemma 3.3,
<https://doi.org/10.1137/S0097539705447360>. -/
public theorem_wanted smoothingParameter_le_lastMinimum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (hn : 0 < Module.finrank ℝ E)
    (ε : ℝ) (hε : 0 < ε) :
    smoothingParameter L ε ≤
      Real.sqrt (Real.log (2 * (Module.finrank ℝ E : ℝ) * (1 + 1 / ε)) / Real.pi) *
        ZLattice.lastMinimum L

/-- **Negligible-error smoothing from the last successive minimum.** For any eventually
positive comparison factor `g` such that `√(log n) = o(g(n))`, there is a positive negligible
error function `ε` such that, for all sufficiently large dimensions `n` and all full-rank
lattices `L` of that dimension, `η_{ε(n)}(L) ≤ g(n) · λ_n(L)`. The choice of `ε` is uniform
in the lattice. Eventual positivity specifies the positive-factor convention in `ω(√(log n))`.

Source: D. Micciancio and O. Regev, *Worst-Case to Average-Case Reductions Based on Gaussian
Measures*, SIAM Journal on Computing 37(1), 2007, the corollary in Lemma 3.3,
<https://doi.org/10.1137/S0097539705447360>. -/
public theorem_wanted smoothingParameter_le_lastMinimum_of_negligible (g : ℕ → ℝ)
    (hgPos : ∀ᶠ n in atTop, 0 < g n)
    (hg : (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ))) =o[atTop] g) :
    ∃ ε : ℕ → ℝ, Framework.NegligibleAdv ε ∧ (∀ n, 0 < ε n) ∧
      ∀ᶠ n in atTop, ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L],
        Module.finrank ℝ E = n → smoothingParameter L (ε n) ≤ g n * ZLattice.lastMinimum L

end Cslib.Crypto.SmoothingParameter
