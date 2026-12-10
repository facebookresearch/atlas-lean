/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.MultiphaseGliomaAcidity

/-!
# Global weak solutions of the multiphase glioma–acidity model

For the multiphase glioma–acidity cross-diffusion system of
`Domains.Biology.CancerGenomics.MultiphaseGliomaAcidity`, with no-flux boundary conditions on a
bounded Lipschitz domain, every admissible initial datum with values in the closed state set has a
global weak solution with values in that set. `exists_isWeakSolution` takes equal drag
coefficients `K_cn = K_cm` between glioma cells and the other two phases (`ε_c = 0`) and any
`K_mn ≥ K_cm`, and concludes `IsWeakSolution`. `exists_isWeakSolution_of_ordered` takes any
`K_cm ≤ K_cn ≤ K_mn` and concludes `IsDualWeakSolution`, which adds a time derivative in
`L²_loc((H¹)′)` and the initial data in `L²(Ω)`. Both take the positivity conditions (4.3)–(4.4)
and a total flux `J_sum` that is divergence-free with zero normal component in the weak sense.

## References

* P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
  acidosis*, arXiv:2106.15241 (2021), Theorem 4.3.
-/

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.MultiphaseGliomaAcidityWanted

open MeasureTheory Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.MultiphaseGliomaAcidity

/-- **Global weak solutions of the multiphase glioma–acidity model.** Let the model parameters `p`
satisfy `K_cm ≤ K_cn ≤ K_mn` with `K_cn = K_cm`, and the positivity conditions (4.3)–(4.4)
(`Params.PositivityConditions`). Let `Ω ⊆ ℝⁿ` be open, connected and bounded, with Lipschitz
boundary: for every boundary point `x` of `Ω` there are `r > 0`, a unit vector `e` and a Lipschitz
function `γ : ℝⁿ → ℝ` with `Ω ∩ B(x, r) = {y ∈ B(x, r) : ⟪y, e⟫ < γ(y - ⟪y, e⟫ e)}`. Let the
reaction terms `f_c, f_m, f_h` be Lipschitz on the closed state set with the sign conditions of
`ReactionHypotheses`, let the total flux `J_sum` lie in `L²((0, T) × Ω)` for every `T > 0` and be
divergence-free with zero normal component in the weak sense (`TotalFluxAdmissible`), and let
`(u_c0, u_m0, h_0)` satisfy `u_c0, u_m0 ∈ L^∞(Ω)`, `h_0 ∈ L²(Ω)` with values in the closed state
set almost everywhere (`IsInitialDatum`). Then there are `u_c, u_m, h` and spatial gradient
witnesses `Du_c, Du_m, Dh` forming a global weak solution of the no-flux problem with these data,
with values in the closed state set (`IsWeakSolution`).

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), Theorem 4.3 with conditions (4.3)–(4.4) and (4.12a)–(4.12c)
and solution notion (4.13)–(4.14), in the case $K_{cn} = K_{cm}$, for the system
(3.51a)–(3.51c), (3.11); the theorem takes any total flux in
$L^2_{\mathrm{loc}}([0, \infty); L^2(\Omega)^n)$ and does not assume (3.51d). -/
public theorem_wanted exists_isWeakSolution {N : ℕ} (p : Params) (hK : p.Ordered)
    (hcn : p.Kcn = p.Kcm) (hpos : p.PositivityConditions) {Ω : Set (E N)} (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩL : ∀ x ∈ frontier Ω, ∃ r > 0, ∃ e : E N, ‖e‖ = 1 ∧ ∃ (L : NNReal) (γ : E N → ℝ),
      LipschitzWith L γ ∧
        Ω ∩ Metric.ball x r = {y ∈ Metric.ball x r | inner ℝ y e < γ (y - inner ℝ y e • e)})
    {fc fm fh : ℝ × ℝ × ℝ → ℝ} (hf : ReactionHypotheses fc fm fh)
    {J : ℝ → Fin N → E N → ℝ} (hJ : TotalFluxAdmissible Ω J)
    {uc0 um0 h0 : E N → ℝ} (hdata : IsInitialDatum Ω uc0 um0 h0) :
    ∃ (uc um h : ℝ → E N → ℝ) (Duc Dum Dh : ℝ → Fin N → E N → ℝ),
      IsWeakSolution p Ω fc fm fh J uc0 um0 h0 uc um h Duc Dum Dh

/-- **Global weak solutions of the multiphase glioma–acidity model for ordered drag.** Let the
model parameters `p` satisfy `K_cm ≤ K_cn ≤ K_mn` (`Params.Ordered`) and the positivity conditions
(4.3)–(4.4) (`Params.PositivityConditions`). Let `Ω ⊆ ℝⁿ` be open, connected and bounded, with
Lipschitz boundary: for every boundary point `x` of `Ω` there are `r > 0`, a unit vector `e` and a
Lipschitz function `γ : ℝⁿ → ℝ` with `Ω ∩ B(x, r) = {y ∈ B(x, r) : ⟪y, e⟫ < γ(y - ⟪y, e⟫ e)}`. Let
the reaction terms `f_c, f_m, f_h` be Lipschitz on the closed state set with the sign conditions of
`ReactionHypotheses`, let the total flux `J_sum` lie in `L²((0, T) × Ω)` for every `T > 0` and be
divergence-free with zero normal component in the weak sense (`TotalFluxAdmissible`), and let
`(u_c0, u_m0, h_0)` satisfy `u_c0, u_m0 ∈ L^∞(Ω)`, `h_0 ∈ L²(Ω)` with values in the closed state
set almost everywhere (`IsInitialDatum`). Then there are `u_c, u_m, h` and spatial gradient
witnesses `Du_c, Du_m, Dh` forming a global weak solution of the no-flux problem with these data,
with values in the closed state set, whose time derivatives lie in `L²_loc([0, ∞); H¹(Ω)′)` and
whose initial data are taken in `L²(Ω)` (`IsDualWeakSolution`).

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), Theorem 4.3 with conditions (4.3)–(4.4) and (4.12a)–(4.12c)
and solution notion (4.13)–(4.14), for the system (3.51a)–(3.51c), (3.11); the theorem takes any
total flux in $L^2_{\mathrm{loc}}([0, \infty); L^2(\Omega)^n)$ and does not assume (3.51d). -/
public theorem_wanted exists_isWeakSolution_of_ordered {N : ℕ} (p : Params) (hK : p.Ordered)
    (hpos : p.PositivityConditions) {Ω : Set (E N)} (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩL : ∀ x ∈ frontier Ω, ∃ r > 0, ∃ e : E N, ‖e‖ = 1 ∧ ∃ (L : NNReal) (γ : E N → ℝ),
      LipschitzWith L γ ∧
        Ω ∩ Metric.ball x r = {y ∈ Metric.ball x r | inner ℝ y e < γ (y - inner ℝ y e • e)})
    {fc fm fh : ℝ × ℝ × ℝ → ℝ} (hf : ReactionHypotheses fc fm fh)
    {J : ℝ → Fin N → E N → ℝ} (hJ : TotalFluxAdmissible Ω J)
    {uc0 um0 h0 : E N → ℝ} (hdata : IsInitialDatum Ω uc0 um0 h0) :
    ∃ (uc um h : ℝ → E N → ℝ) (Duc Dum Dh : ℝ → Fin N → E N → ℝ),
      IsDualWeakSolution p Ω fc fm fh J uc0 um0 h0 uc um h Duc Dum Dh

end WantedExt.Biology.CancerGenomics.MultiphaseGliomaAcidityWanted

end
