/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.Trade.BRSCutoff

@[expose] public section

/-!
# Existence of the free-entry cutoff in the Bernard–Redding–Schott model

The uniqueness half of the free-entry cutoff theorem is proved in
`Domains.Economics.Trade.BRSCutoff.cutoff_unique`; this file states the existence half.
-/

open MeasureTheory Set

namespace WantedExt.Economics.BRSCutoffWanted

/-- **A free-entry cutoff exists.** For `f, δ, f_e > 0`, `σ > 1`, a productivity measure `μ` that
gives `(0, ∞)` positive mass and integrable `φ^(σ−1)` on `(0, ∞)`, the free-entry equation
`(f/δ) ∫_{(c,∞)} ((φ/c)^(σ−1) − 1) dμ = f_e` has a solution `c > 0`; by `cutoff_unique` it is the
unique one.

The intended proof: the entry value is continuous in `c > 0` by dominated convergence (the
integrand is dominated by `φ^(σ−1)/c₀^(σ−1)` for `c ≥ c₀`), tends to `∞` as `c → 0⁺` by monotone
convergence (the positive part increases to `∞` on `(0, ∞)`, which has positive mass), and tends to
`0` as `c → ∞` (it is at most `(f/δ) c^(1−σ) ∫ φ^(σ−1) dμ`); the intermediate value theorem then
gives a solution.

Source: A. B. Bernard, S. J. Redding and P. K. Schott, "Comparative advantage and heterogeneous
firms", CEP Discussion Paper 643 (2004), equation (13) and Appendix A1 (the
cutoff is pinned down by free entry, and the existence argument; the integrability assumption is
the one under which the left side is finite, which the source leaves implicit). -/
theorem_wanted exists_cutoff (μ : Measure ℝ) {f δ σ fe : ℝ} (hf : 0 < f) (hδ : 0 < δ)
    (hσ : 1 < σ) (hfe : 0 < fe) (hmass : μ (Ioi 0) ≠ 0)
    (hint : IntegrableOn (fun φ => φ ^ (σ - 1)) (Ioi 0) μ) :
    ∃ c : ℝ, 0 < c ∧ Domains.Economics.Trade.BRSCutoff.entryValue μ f δ σ c = fe

end WantedExt.Economics.BRSCutoffWanted
