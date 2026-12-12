/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Order.Monotone.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Signaling, screening and durable-goods monopoly

Spence job-market signaling with the Cho–Kreps intuitive criterion, Rothschild–Stiglitz
competitive insurance screening, and the Coase conjecture of Gul, Sonnenschein and Wilson.
-/

@[expose] public section

namespace WantedExt.Economics.SignalingScreeningDurableGoodsWanted

/-! ## Job-market signaling -/

/-- **Job-market signaling model.** Types `0 < θL < θH`, prior `prior ∈ (0, 1)` on `θH`, and an
education cost `c e θ` that is continuous, vanishes at `e = 0`, is strictly increasing and
unbounded in `e ≥ 0`, and satisfies single crossing: `c e' θ - c e θ` is strictly decreasing in
`θ` whenever `0 ≤ e < e'`. Source: M. Spence, *Job Market Signaling*, Q. J. Econ. 87 (1973),
https://doi.org/10.2307/1882010. -/
structure SpenceModel where
  /-- The low productivity. -/
  θL : ℝ
  /-- The high productivity. -/
  θH : ℝ
  /-- The prior probability of the high type. -/
  prior : ℝ
  /-- The education cost `c e θ`. -/
  c : ℝ → ℝ → ℝ
  θL_pos : 0 < θL
  θL_lt_θH : θL < θH
  prior_pos : 0 < prior
  prior_lt_one : prior < 1
  c_cont : Continuous (Function.uncurry c)
  c_zero : ∀ θ, c 0 θ = 0
  c_strictMono : ∀ θ, StrictMonoOn (fun e => c e θ) (Set.Ici 0)
  c_unbounded : ∀ θ B, ∃ e, 0 ≤ e ∧ B ≤ c e θ
  singleCrossing : ∀ e e', 0 ≤ e → e < e' → StrictAnti (fun θ => c e' θ - c e θ)

namespace SpenceModel

/-- **Productivity of a type**, `true` for `θH` and `false` for `θL`. Source: Spence (1973),
https://doi.org/10.2307/1882010. -/
def type (M : SpenceModel) (b : Bool) : ℝ :=
  if b then M.θH else M.θL

/-- **Competitive wage** `w(e) = β(e) θH + (1 - β(e)) θL`. Source: Spence (1973),
https://doi.org/10.2307/1882010. -/
noncomputable def wage (M : SpenceModel) (β : ℝ → ℝ) (e : ℝ) : ℝ :=
  β e * M.θH + (1 - β e) * M.θL

/-- **Worker payoff** `w(e) - c(e, θ)`. Source: Spence (1973), https://doi.org/10.2307/1882010. -/
noncomputable def payoff (M : SpenceModel) (β : ℝ → ℝ) (b : Bool) (e : ℝ) : ℝ :=
  M.wage β e - M.c e (M.type b)

/-- **Mixed education strategy**: a Borel probability measure on education levels `e ≥ 0`.
Source: Spence (1973), https://doi.org/10.2307/1882010. -/
def IsMixedStrategy (σ : MeasureTheory.Measure ℝ) : Prop :=
  MeasureTheory.IsProbabilityMeasure σ ∧ σ (Set.Iio 0) = 0

/-- **Population law of education** `π σ_H + (1 - π) σ_L`. Source: Cho–Kreps (1987),
https://doi.org/10.2307/1885060. -/
noncomputable def educationLaw (M : SpenceModel) (σ : Bool → MeasureTheory.Measure ℝ) :
    MeasureTheory.Measure ℝ :=
  ENNReal.ofReal M.prior • σ true + ENNReal.ofReal (1 - M.prior) • σ false

/-- **Perfect Bayesian equilibrium.** Each type's strategy is a mixed strategy supported on
optimal education levels, and the measurable belief `β` is derived by Bayes' rule from the
prior and the strategies: `∫_E β d(π σ_H + (1 - π) σ_L) = π σ_H(E)` for every Borel set `E`.
Source: Cho–Kreps, Q. J. Econ. 102 (1987), https://doi.org/10.2307/1885060. -/
def IsPBE (M : SpenceModel) (σ : Bool → MeasureTheory.Measure ℝ) (β : ℝ → ℝ) : Prop :=
  (∀ b, IsMixedStrategy (σ b)) ∧ Measurable β ∧ (∀ e, 0 ≤ β e ∧ β e ≤ 1) ∧
    (∀ b, ∀ᶠ e in MeasureTheory.ae (σ b), ∀ e', 0 ≤ e' → M.payoff β b e' ≤ M.payoff β b e) ∧
    ∀ E : Set ℝ, MeasurableSet E →
      MeasureTheory.integral ((M.educationLaw σ).restrict E) β = M.prior * (σ true E).toReal

/-- **Equilibrium dominance**: `θH - c(e, θ) < u*(θ)`, the equilibrium payoff of type `θ`
(attained almost surely under its strategy). Source: Cho–Kreps (1987),
https://doi.org/10.2307/1885060. -/
def EqDominated (M : SpenceModel) (σ : Bool → MeasureTheory.Measure ℝ) (β : ℝ → ℝ) (b : Bool)
    (e : ℝ) : Prop :=
  ∀ᶠ e0 in MeasureTheory.ae (σ b), M.θH - M.c e (M.type b) < M.payoff β b e0

/-- **Surviving belief at `e`**: concentrated on the types for which `e` is not equilibrium
dominated, unrestricted when every type finds `e` dominated. Source: Cho–Kreps (1987),
https://doi.org/10.2307/1885060. -/
def SurvivingBelief (M : SpenceModel) (σ : Bool → MeasureTheory.Measure ℝ) (β : ℝ → ℝ)
    (e q : ℝ) : Prop :=
  0 ≤ q ∧ q ≤ 1 ∧ (¬ (M.EqDominated σ β true e ∧ M.EqDominated σ β false e) →
    (M.EqDominated σ β true e → q = 0) ∧ (M.EqDominated σ β false e → q = 1))

/-- **Failure of the intuitive criterion**: some level `e ≥ 0` chosen with probability zero
and some type for which `e` is not equilibrium dominated strictly prefers `e` under every wage
from a surviving belief. Source: Cho–Kreps (1987), https://doi.org/10.2307/1885060. -/
def FailsIntuitive (M : SpenceModel) (σ : Bool → MeasureTheory.Measure ℝ) (β : ℝ → ℝ) :
    Prop :=
  ∃ e, 0 ≤ e ∧ σ true {e} = 0 ∧ σ false {e} = 0 ∧ ∃ b, ¬ M.EqDominated σ β b e ∧
    ∀ q, M.SurvivingBelief σ β e q → ∀ᶠ e0 in MeasureTheory.ae (σ b),
      M.payoff β b e0 < q * M.θH + (1 - q) * M.θL - M.c e (M.type b)

end SpenceModel

/-- **Separating profile**: the two types' strategies are carried by disjoint Borel sets.
Source: Spence (1973), https://doi.org/10.2307/1882010. -/
def IsSeparating (σ : Bool → MeasureTheory.Measure ℝ) : Prop :=
  ∃ E : Set ℝ, MeasurableSet E ∧ σ true Eᶜ = 0 ∧ σ false E = 0

/-- **Pooling profile**: both types choose the same level. Source: Spence (1973),
https://doi.org/10.2307/1882010. -/
def IsPooling (σ : Bool → MeasureTheory.Measure ℝ) : Prop :=
  ∃ e, σ true = MeasureTheory.Measure.dirac e ∧ σ false = MeasureTheory.Measure.dirac e

/-- **Spence signaling and the Cho–Kreps intuitive criterion.** (1) There is a continuum of
separating PBE (the high type's level ranging over an interval) and a pooling PBE. (2) With
`e* > 0` and `c(e*, θL) = θH - θL`, some PBE satisfying the intuitive criterion has the low type
choose `0` at wage `θL` and the high type choose `e*` at wage `θH`, and every PBE satisfying the
intuitive criterion has this outcome. Mixed strategies are Borel probability measures on
education levels. Sources: M. Spence, Q. J. Econ. 87 (1973),
355–374,
https://doi.org/10.2307/1882010; I.-K. Cho and D. M. Kreps, Q. J. Econ. 102 (1987), 179–221,
https://doi.org/10.2307/1885060. -/
public theorem_wanted spence_cho_kreps_intuitive_criterion (M : SpenceModel) :
    (∃ e1 e2 : ℝ, e1 < e2 ∧ ∀ e ∈ Set.Icc e1 e2, ∃ σ β, M.IsPBE σ β ∧ IsSeparating σ ∧
      σ true = MeasureTheory.Measure.dirac e ∧ σ false = MeasureTheory.Measure.dirac 0) ∧
    (∃ σ β, M.IsPBE σ β ∧ IsPooling σ) ∧
    ∀ estar, 0 < estar → M.c estar M.θL = M.θH - M.θL →
      (∃ σ β, M.IsPBE σ β ∧ ¬ M.FailsIntuitive σ β ∧ σ false = MeasureTheory.Measure.dirac 0 ∧
        σ true = MeasureTheory.Measure.dirac estar ∧ β 0 = 0 ∧ β estar = 1) ∧
      ∀ σ β, M.IsPBE σ β → ¬ M.FailsIntuitive σ β →
        σ false = MeasureTheory.Measure.dirac 0 ∧ σ true = MeasureTheory.Measure.dirac estar ∧
          β 0 = 0 ∧ β estar = 1

/-! ## Competitive insurance screening -/

/-- **Competitive insurance screening model.** Wealth `W`, loss `d ∈ (0, W)`, loss
probabilities `0 < pL < pH < 1`, and a strictly increasing, strictly concave utility `u`; the
fraction `λ` of high-risk individuals is a separate parameter. Source: M. Rothschild and
J. Stiglitz, Q. J. Econ. 90 (1976), https://doi.org/10.2307/1885326. -/
structure InsuranceModel where
  /-- Initial wealth. -/
  W : ℝ
  /-- The loss. -/
  d : ℝ
  /-- The low loss probability. -/
  pL : ℝ
  /-- The high loss probability. -/
  pH : ℝ
  /-- The common utility. -/
  u : ℝ → ℝ
  d_pos : 0 < d
  d_lt : d < W
  pL_pos : 0 < pL
  pL_lt_pH : pL < pH
  pH_lt_one : pH < 1
  u_strictMono : StrictMono u
  u_strictConcave : StrictConcaveOn ℝ Set.univ u

/-- **Expected profit** `Π(p, α) = (1 - p) α₁ - p α₂` of a contract (premium `α₁`, net payment
`α₂` after a loss). Source: Rothschild–Stiglitz (1976), https://doi.org/10.2307/1885326. -/
noncomputable def profit (p : ℝ) (α : ℝ × ℝ) : ℝ :=
  (1 - p) * α.1 - p * α.2

namespace InsuranceModel

/-- **Expected utility** `V(p, α) = (1 - p) u(W - α₁) + p u(W - d + α₂)`. Source:
Rothschild–Stiglitz (1976), https://doi.org/10.2307/1885326. -/
noncomputable def V (M : InsuranceModel) (p : ℝ) (α : ℝ × ℝ) : ℝ :=
  (1 - p) * M.u (M.W - α.1) + p * M.u (M.W - M.d + α.2)

open Classical in
/-- **Entrant's expected profit** from offering `β` against the menu `(αL, αH)`: each type buys
`β` exactly when it strictly prefers `β` to its own contract. Source: Rothschild–Stiglitz
(1976), https://doi.org/10.2307/1885326. -/
noncomputable def entrantProfit (M : InsuranceModel) (lam : ℝ) (αL αH β : ℝ × ℝ) : ℝ :=
  (if M.V M.pH αH < M.V M.pH β then lam * profit M.pH β else 0) +
    (if M.V M.pL αL < M.V M.pL β then (1 - lam) * profit M.pL β else 0)

/-- **Rothschild–Stiglitz equilibrium.** Each type weakly prefers its own contract, no contract
in the menu makes negative expected profit given who buys it, and no outside contract would
make strictly positive expected profit. Source: Rothschild–Stiglitz (1976),
https://doi.org/10.2307/1885326. -/
def IsEquilibrium (M : InsuranceModel) (lam : ℝ) (αL αH : ℝ × ℝ) : Prop :=
  M.V M.pL αH ≤ M.V M.pL αL ∧ M.V M.pH αL ≤ M.V M.pH αH ∧
    (αL = αH → 0 ≤ lam * profit M.pH αH + (1 - lam) * profit M.pL αL) ∧
    (αL ≠ αH → 0 ≤ profit M.pL αL ∧ 0 ≤ profit M.pH αH) ∧
    ∀ β, M.entrantProfit lam αL αH β ≤ 0

/-- **High-risk full insurance at fair odds**: premium `pH d`, net payment `d - pH d`, wealth
`W - pH d` in both states. Source: Rothschild–Stiglitz (1976), https://doi.org/10.2307/1885326. -/
def fullInsuranceH (M : InsuranceModel) : ℝ × ℝ :=
  (M.pH * M.d, M.d - M.pH * M.d)

/-- **Low-risk candidate contract**: maximizes `V(pL, ·)` on `Π(pL, α) = 0` subject to
`V(pH, α) ≤ V(pH, αH)`. Source: Rothschild–Stiglitz (1976), https://doi.org/10.2307/1885326. -/
def IsLowContract (M : InsuranceModel) (α : ℝ × ℝ) : Prop :=
  profit M.pL α = 0 ∧ M.V M.pH α ≤ M.V M.pH M.fullInsuranceH ∧
    ∀ α', profit M.pL α' = 0 → M.V M.pH α' ≤ M.V M.pH M.fullInsuranceH →
      M.V M.pL α' ≤ M.V M.pL α

end InsuranceModel

/-- **Rothschild–Stiglitz competitive insurance screening theorem.** The candidate `αL`
exists and is unique, and for `λ ∈ (0, 1)`: (1) no
equilibrium is pooling; (2) in every equilibrium the high-risk type buys `αH` (full insurance
at fair odds) and the low-risk type buys the candidate `αL`, which insures only partially;
(3) `{αH, αL}` is an equilibrium iff no contract preferred by the low-risk type to `αL` earns
positive expected profit at the average loss probability `λ pH + (1 - λ) pL`; and no
equilibrium exists when `λ` is small enough. Source: M. Rothschild and J. Stiglitz, Q. J. Econ.
90 (1976), 629–649, https://doi.org/10.2307/1885326. -/
public theorem_wanted rothschild_stiglitz_screening (M : InsuranceModel) :
    (∃! α, M.IsLowContract α) ∧
    (∀ lam αL αH, 0 < lam → lam < 1 → M.IsEquilibrium lam αL αH → αL ≠ αH) ∧
    (∀ lam αL αH, 0 < lam → lam < 1 → M.IsEquilibrium lam αL αH →
      αH = M.fullInsuranceH ∧ M.IsLowContract αL ∧ 0 < αL.1 + αL.2 ∧ αL.1 + αL.2 < M.d) ∧
    (∀ lam αL, 0 < lam → lam < 1 → M.IsLowContract αL →
      (M.IsEquilibrium lam αL M.fullInsuranceH ↔
        ∀ α, M.V M.pL αL < M.V M.pL α → profit (lam * M.pH + (1 - lam) * M.pL) α ≤ 0)) ∧
    ∃ lam0, 0 < lam0 ∧ lam0 < 1 ∧
      ∀ lam, 0 < lam → lam < lam0 → ∀ αL αH, ¬ M.IsEquilibrium lam αL αH

/-! ## Durable-goods monopoly -/

/-- **Durable-goods monopoly model.** Unit cost `c ≥ 0`, valuations distributed by `F` on
`[vlo, vhi]` with `c ≤ vlo < vhi` (`F` continuous, nondecreasing on `ℝ`, strictly increasing on
`[vlo, vhi]`, `0` below `vlo` and `1` above `vhi`), and interest rate `ρ > 0`. Source: F. Gul,
H. Sonnenschein and R. Wilson, J. Econ. Theory 39 (1986),
https://doi.org/10.1016/0022-0531(86)90024-4. -/
structure DurableMonopolyModel where
  /-- The unit cost. -/
  c : ℝ
  /-- The lowest valuation. -/
  vlo : ℝ
  /-- The highest valuation. -/
  vhi : ℝ
  /-- The valuation distribution function. -/
  F : ℝ → ℝ
  /-- The interest rate. -/
  ρ : ℝ
  c_nonneg : 0 ≤ c
  c_le : c ≤ vlo
  vlo_lt : vlo < vhi
  F_cont : Continuous F
  F_mono : Monotone F
  F_strictMonoOn : StrictMonoOn F (Set.Icc vlo vhi)
  F_eq_zero : ∀ v, v ≤ vlo → F v = 0
  F_eq_one : ∀ v, vhi ≤ v → F v = 1
  ρ_pos : 0 < ρ

namespace DurableMonopolyModel

/-- **Per-period discount factor** `δ = exp(-ρ z)`. Source: Gul–Sonnenschein–Wilson (1986),
https://doi.org/10.1016/0022-0531(86)90024-4. -/
noncomputable def discount (M : DurableMonopolyModel) (z : ℝ) : ℝ :=
  Real.exp (-(M.ρ * z))

/-- **Remaining-buyer cutoff** after a price history (newest price first): buyers with
valuation below the cutoff remain; facing price `p` after history `h`, the remaining buyers
with valuation at least `k h p` buy. Source: Gul–Sonnenschein–Wilson (1986),
https://doi.org/10.1016/0022-0531(86)90024-4. -/
def cutoff (M : DurableMonopolyModel) (k : List ℝ → ℝ → ℝ) : List ℝ → ℝ
  | [] => M.vhi
  | p :: h => min (cutoff M k h) (k h p)

/-- **Price path** generated by the seller's strategy `σ` from history `h`. Source:
Gul–Sonnenschein–Wilson (1986), https://doi.org/10.1016/0022-0531(86)90024-4. -/
def pricePath (σ : List ℝ → ℝ) (h : List ℝ) : ℕ → List ℝ
  | 0 => h
  | t + 1 => σ (pricePath σ h t) :: pricePath σ h t

/-- **Seller's discounted profit** from history `h`: `Σ δᵗ (pₜ - c)` times the mass sold in
period `t`. Source: Gul–Sonnenschein–Wilson (1986),
https://doi.org/10.1016/0022-0531(86)90024-4. -/
noncomputable def sellerProfit (M : DurableMonopolyModel) (z : ℝ) (σ : List ℝ → ℝ)
    (k : List ℝ → ℝ → ℝ) (h : List ℝ) : ℝ :=
  ∑' t, M.discount z ^ t * (σ (pricePath σ h t) - M.c) *
    (M.F (M.cutoff k (pricePath σ h t)) - M.F (M.cutoff k (pricePath σ h (t + 1))))

open Classical in
/-- **Buyer's continuation value** from history `h` under the profile: the discounted surplus
`δ^(t+1) (v - pₜ)` at the first future period `t` at which a buyer of valuation `v` buys.
Source: Gul–Sonnenschein–Wilson (1986), https://doi.org/10.1016/0022-0531(86)90024-4. -/
noncomputable def buyerContinuation (M : DurableMonopolyModel) (z : ℝ) (σ : List ℝ → ℝ)
    (k : List ℝ → ℝ → ℝ) (h : List ℝ) (v : ℝ) : ℝ :=
  ∑' t, if k (pricePath σ h t) (σ (pricePath σ h t)) ≤ v ∧
      ∀ s < t, v < k (pricePath σ h s) (σ (pricePath σ h s)) then
    M.discount z ^ (t + 1) * (v - σ (pricePath σ h t)) else 0

/-- **Subgame-perfect equilibrium** with period length `z`: after every history the seller's
strategy is optimal, and every buyer valuation buys exactly when buying now is weakly better
than waiting. Source: Gul–Sonnenschein–Wilson (1986),
https://doi.org/10.1016/0022-0531(86)90024-4. -/
def IsSPE (M : DurableMonopolyModel) (z : ℝ) (σ : List ℝ → ℝ) (k : List ℝ → ℝ → ℝ) :
    Prop :=
  (∀ h σ', M.sellerProfit z σ' k h ≤ M.sellerProfit z σ k h) ∧
    ∀ h p v, v ∈ Set.Icc M.vlo M.vhi →
      (k h p ≤ v → M.buyerContinuation z σ k (p :: h) v ≤ v - p) ∧
      (v < k h p → v - p ≤ M.buyerContinuation z σ k (p :: h) v)

/-- **Stationary buyers**: the remaining buyers' purchase decision depends only on the current
price. Source: Gul–Sonnenschein–Wilson (1986), https://doi.org/10.1016/0022-0531(86)90024-4. -/
def IsStationary (M : DurableMonopolyModel) (k : List ℝ → ℝ → ℝ) : Prop :=
  ∃ R : ℝ → ℝ, ∀ h p, ∀ v ∈ Set.Icc M.vlo M.vhi, v < M.cutoff k h →
    (k h p ≤ v ↔ R p ≤ v)

/-- **Lipschitz condition at `vlo`**: `F v ≥ (v - vlo) / L` on `[vlo, vlo + η]`. Source:
Gul–Sonnenschein–Wilson (1986), https://doi.org/10.1016/0022-0531(86)90024-4. -/
def LipschitzAtLow (M : DurableMonopolyModel) : Prop :=
  ∃ L, 0 < L ∧ ∃ η, 0 < η ∧ η ≤ M.vhi - M.vlo ∧
    ∀ v ∈ Set.Icc M.vlo (M.vlo + η), (v - M.vlo) / L ≤ M.F v

end DurableMonopolyModel

/-- **Coase conjecture.** Gap case (`vlo > c`, Lipschitz at `vlo`): for every `z > 0` the
buyers are stationary in every SPE, and for every `ε > 0` there is `z̄ > 0` with the initial
price of every SPE below `vlo + ε` whenever `z < z̄`. No-gap case (`vlo = c`, Lipschitz at
`vlo`; Gul–Sonnenschein–Wilson, Theorem 3): for every `ε > 0` there is `z̄ > 0` with the
initial price of every stationary SPE below `c + ε` whenever `z < z̄`. Source: F. Gul,
H. Sonnenschein and R. Wilson, J. Econ. Theory 39 (1986), 155–190,
https://doi.org/10.1016/0022-0531(86)90024-4. -/
public theorem_wanted coase_conjecture (M : DurableMonopolyModel) :
    (M.c < M.vlo → M.LipschitzAtLow →
      (∀ z, 0 < z → ∀ σ k, M.IsSPE z σ k → M.IsStationary k) ∧
      ∀ ε, 0 < ε → ∃ zbar, 0 < zbar ∧ ∀ z, 0 < z → z < zbar →
        ∀ σ k, M.IsSPE z σ k → σ [] < M.vlo + ε) ∧
    (M.c = M.vlo → M.LipschitzAtLow →
      ∀ ε, 0 < ε → ∃ zbar, 0 < zbar ∧ ∀ z, 0 < z → z < zbar →
        ∀ σ k, M.IsSPE z σ k → M.IsStationary k → σ [] < M.c + ε)

end WantedExt.Economics.SignalingScreeningDurableGoodsWanted
