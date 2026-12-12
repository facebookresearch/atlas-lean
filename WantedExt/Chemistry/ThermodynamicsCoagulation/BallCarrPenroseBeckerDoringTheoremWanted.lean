/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # The Ball–Carr–Penrose theorem for the Becker–Döring cluster equations -/

@[expose] public section

namespace WantedExt.Chemistry.ThermodynamicsCoagulation

open MeasureTheory Set Filter Topology Asymptotics

/-- A state of the Becker–Döring system: a sequence `c = (c_r)_{r ≥ 1}` of cluster concentrations
in the positive cone `X⁺` of the Banach space `X` with norm `‖c‖ = ∑_{r ≥ 1} r |c_r|`. The index
`0` is unused and fixed to `c₀ = 0`. -/
def IsBeckerDoringState (c : ℕ → ℝ) : Prop :=
  c 0 = 0 ∧ (∀ r, 0 ≤ c r) ∧ Summable (fun r : ℕ => (r : ℝ) * |c r|)

/-- The norm `‖c‖ = ∑_{r ≥ 1} r |c_r|` of the weighted sequence space `X`. -/
noncomputable def beckerDoringNorm (c : ℕ → ℝ) : ℝ :=
  ∑' r : ℕ, (r : ℝ) * |c r|

/-- The density `ρ(c) = ∑_{r ≥ 1} r c_r` (total number of monomers per unit volume). -/
noncomputable def beckerDoringDensity (c : ℕ → ℝ) : ℝ :=
  ∑' r : ℕ, (r : ℝ) * c r

/-- The net flux `J_r = a_r c₁ c_r - b_{r+1} c_{r+1}` from clusters of size `r` to size `r + 1`. -/
def beckerDoringFlux (a b : ℕ → ℝ) (c : ℕ → ℝ) (r : ℕ) : ℝ :=
  a r * c 1 * c r - b (r + 1) * c (r + 1)

/-- `c : [0, ∞) → X⁺` is a global solution of the Becker–Döring equations
`ċ₁ = -J₁ - ∑_{r ≥ 1} J_r`, `ċ_r = J_{r-1} - J_r` (`r ≥ 2`): each `c(t)` is a state, `‖c(t)‖`
is bounded on compact time intervals, each `c_r` is continuous, `∑_r a_r c_r ∈ L¹_loc`, and the
equations hold in integrated form. -/
def IsBeckerDoringSolution (a b : ℕ → ℝ) (c : ℝ → ℕ → ℝ) : Prop :=
  (∀ t, 0 ≤ t → IsBeckerDoringState (c t)) ∧
  (∀ T, 0 ≤ T → ∃ M : ℝ, ∀ t ∈ Icc 0 T, beckerDoringNorm (c t) ≤ M) ∧
  (∀ r, ContinuousOn (fun t => c t r) (Ici 0)) ∧
  (∀ T, 0 ≤ T → IntegrableOn (fun t => ∑' r, a r * c t r) (Icc 0 T)) ∧
  (∀ t, 0 ≤ t → c t 1 = c 0 1 - ∫ s in (0 : ℝ)..t,
    (beckerDoringFlux a b (c s) 1 + ∑' r, beckerDoringFlux a b (c s) (r + 1))) ∧
  ∀ r, 2 ≤ r → ∀ t, 0 ≤ t → c t r = c 0 r + ∫ s in (0 : ℝ)..t,
    (beckerDoringFlux a b (c s) (r - 1) - beckerDoringFlux a b (c s) r)

/-- The equilibrium weights `Q₁ = 1`, `Q_r = ∏_{j=1}^{r-1} a_j / b_{j+1}`; the equilibria are
`c_r = Q_r z^r`. -/
noncomputable def beckerDoringQ (a b : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∏ j ∈ Finset.Ico 1 r, a j / b (j + 1)

/-- **The Ball–Carr–Penrose theorem: existence, density conservation, uniqueness.**
Let the rates satisfy `a_r > 0`, `b_{r+1} > 0` and (H1) `a_r ≤ K r`, `b_r ≤ K r` for some
`K > 0`. Then for every initial state `c(0) ∈ X⁺` there is a global solution of the Becker–Döring
equations with `ρ(c(t)) = ρ(c(0))` for all `t ≥ 0`; if moreover `∑_r r² c_r(0) < ∞`, any two
global solutions with this initial state coincide.

Source: J. M. Ball, J. Carr and O. Penrose, *The Becker–Döring cluster equations: basic
properties and asymptotic behaviour of solutions*, Communications in Mathematical Physics 104
(1986), no. 4, 657–692, https://doi.org/10.1007/bf01211070. -/
public theorem_wanted ballCarrPenrose_existence_uniqueness (a b : ℕ → ℝ)
    (ha : ∀ r, 1 ≤ r → 0 < a r) (hb : ∀ r, 2 ≤ r → 0 < b r) (K : ℝ) (hK : 0 < K)
    (hKa : ∀ r, 1 ≤ r → a r ≤ K * r) (hKb : ∀ r, 2 ≤ r → b r ≤ K * r)
    (c₀ : ℕ → ℝ) (hc₀ : IsBeckerDoringState c₀) :
    (∃ c : ℝ → ℕ → ℝ, IsBeckerDoringSolution a b c ∧ c 0 = c₀ ∧
      ∀ t, 0 ≤ t → beckerDoringDensity (c t) = beckerDoringDensity c₀) ∧
    (Summable (fun r : ℕ => (r : ℝ) ^ 2 * c₀ r) →
      ∀ c c' : ℝ → ℕ → ℝ, IsBeckerDoringSolution a b c → IsBeckerDoringSolution a b c' →
        c 0 = c₀ → c' 0 = c₀ → ∀ t, 0 ≤ t → c t = c' t)

/-- **The Ball–Carr–Penrose theorem: asymptotics and condensation.** Assume `a_r > 0`,
`b_{r+1} > 0` and (H1) `a_r ≤ K r`, `b_r ≤ K r`; (H2) `a_r = O(r / ln r)` and
`b_r = O(r / ln r)`; (H3) `z_s = lim_{r → ∞} Q_r^{-1/r}` exists in `(0, ∞)`. Put
`ρ_s = ∑_r r Q_r z_s^r ∈ (0, ∞]`. Let `c` be a density-conserving global solution whose initial
state has density `ρ = ρ(c(0)) > 0`.

1. If `ρ ≤ ρ_s`, there is a unique `z ∈ (0, z_s]` with `ρ(z) = ∑_r r Q_r z^r = ρ`, and
   `‖c(t) - c^{(z)}‖ → 0` as `t → ∞`, where `c^{(z)}_r = Q_r z^r` (strong convergence).
2. If `ρ_s < ρ`, then `c_r(t) → Q_r z_s^r` for every `r ≥ 1` (weak convergence to the critical
   equilibrium). Since `ρ(c^{(z_s)}) = ρ_s < ρ = ρ(c(t))`, this convergence is not in norm: the
   excess `ρ - ρ_s` is carried by clusters of size tending to infinity.

The value `ρ = ρ_s` belongs to the strongly convergent case; when `ρ_s = ∞` every density is
subcritical.

Source: J. M. Ball, J. Carr and O. Penrose, *The Becker–Döring cluster equations: basic
properties and asymptotic behaviour of solutions*, Communications in Mathematical Physics 104
(1986), no. 4, 657–692, https://doi.org/10.1007/bf01211070. -/
public theorem_wanted ballCarrPenrose_asymptotics (a b : ℕ → ℝ)
    (ha : ∀ r, 1 ≤ r → 0 < a r) (hb : ∀ r, 2 ≤ r → 0 < b r) (K : ℝ) (hK : 0 < K)
    (hKa : ∀ r, 1 ≤ r → a r ≤ K * r) (hKb : ∀ r, 2 ≤ r → b r ≤ K * r)
    (hH2a : (fun r : ℕ => a r) =O[atTop] (fun r : ℕ => (r : ℝ) / Real.log r))
    (hH2b : (fun r : ℕ => b r) =O[atTop] (fun r : ℕ => (r : ℝ) / Real.log r))
    (zs : ℝ) (hzs : 0 < zs)
    (hH3 : Tendsto (fun r : ℕ => beckerDoringQ a b r ^ (-(1 : ℝ) / r)) atTop (𝓝 zs))
    (c : ℝ → ℕ → ℝ) (hc : IsBeckerDoringSolution a b c)
    (hcons : ∀ t, 0 ≤ t → beckerDoringDensity (c t) = beckerDoringDensity (c 0))
    (hρ : 0 < beckerDoringDensity (c 0)) :
    let ρ := beckerDoringDensity (c 0)
    let ρs : ENNReal := ∑' r : ℕ, ENNReal.ofReal ((r : ℝ) * beckerDoringQ a b r * zs ^ r)
    (ENNReal.ofReal ρ ≤ ρs →
      ∃ z : ℝ, 0 < z ∧ z ≤ zs ∧ HasSum (fun r : ℕ => (r : ℝ) * beckerDoringQ a b r * z ^ r) ρ ∧
        (∀ z' : ℝ, 0 < z' → z' ≤ zs →
          HasSum (fun r : ℕ => (r : ℝ) * beckerDoringQ a b r * z' ^ r) ρ → z' = z) ∧
        Tendsto (fun t => beckerDoringNorm (fun r => c t r - beckerDoringQ a b r * z ^ r))
          atTop (𝓝 0)) ∧
    (ρs < ENNReal.ofReal ρ →
      ∀ r, 1 ≤ r → Tendsto (fun t => c t r) atTop (𝓝 (beckerDoringQ a b r * zs ^ r)))

end WantedExt.Chemistry.ThermodynamicsCoagulation
