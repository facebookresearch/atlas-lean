/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.DynamicVaccineSupplyESS

/-!
# Evolutionarily stable vaccination limits under dynamic vaccine availability: the case `ρ = 1`

`Domains.Biology.Epidemiology.DynamicVaccineSupplyESS.esss_classification` proves, in its item 1,
that the non-vaccinating response is a self-eradicating ESSS when `ρ < 1` and the net cost of
vaccinating at `(0, 0)` is positive. At `ρ = 1` the state `(0, 0, η*)` is a non-hyperbolic
equilibrium of the non-vaccinating response: there `θ' = -λ θ (θ + ψ) / (η ϱ)`, whose
linearization vanishes, so Lyapunov's indirect method, which the proved module uses for every
attractor, does not decide its stability. That case is recorded below.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.DynamicVaccineSupplyESSWanted

open Domains.Biology.Epidemiology.DynamicVaccineSupplyESS

/-- **Self-eradicating ESSS at `ρ = 1` under dynamic vaccine availability.** Let the rates satisfy
`λ > 0`, `r, d ≥ 0`, `b > d`, `ν_b > 0` and `ν_e ≥ 0`, and the costs `c_{v_2}, c̄_{v_2} > 0`. If
`ρ = λ / (r + b) = 1` and, when `k` influencers are vaccinated, the net cost of vaccinating
(`incentive`) at the fractions `(0, 0)` is positive, then the non-vaccinating follow-the-crowd
response `π(0)` (`fc 0`) is an ESSS (`IsESSS`) with `q* = 0` at a state whose infected and
vaccinated fractions are `(0, 0)`.

Source: V. Singh and V. Kavitha, "Stochastic vaccination game among influencers, leader and
public", arXiv:2304.02380v2 (2023), Section 3: Lemma 1 (for `β < b / ν_b`, `(0, 0, η*)` is an
attractor iff `ρ ≤ 1`) and Lemma 3 (i) (a self-eradicating ESSS when `ρ ≤ 1`), with its proof in
Appendix A. Not stated in the cited source: the hypothesis that the net cost at `(0, 0)` is
positive (that proof evaluates it as `c_{v_1} + (1 - Z / M) c̄_{v_2}`, without the term
`-c_f(Z)` of its Eq. (4)). -/
theorem_wanted isESSS_zero_of_rho_eq_one (P : Params) (C : Costs) (hlam : 0 < P.lam)
    (hr : 0 ≤ P.r) (hd : 0 ≤ P.d) (hbd : P.d < P.b) (hνb : 0 < P.νb) (hνe : 0 ≤ P.νe)
    (hcv2 : 0 < C.cv2) (hcvBar : 0 < C.cvBar) (k : ℕ) (hρ1 : rho P = 1)
    (hh : 0 < incentive P C k 0 0) :
    ∃ x : Fin 3 → ℝ, x 0 = 0 ∧ x 1 = 0 ∧ IsESSS P C k (fc 0) x ∧ fc 0 (x 0) (x 1) = 0

end WantedExt.Biology.Epidemiology.DynamicVaccineSupplyESSWanted
