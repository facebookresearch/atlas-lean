/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Basic

/-!
# Dengue persistence threshold under partial *Wolbachia* invasion

A host–vector SEIR–SEI model for dengue with a constant human population `H` coupled to a mosquito
population in the high-birth-rate limit, where the total mosquito population equals the carrying
capacity `K` and a fraction `p(t)` carries *Wolbachia*. The fraction obeys a bistable equation
`p' = f(p)` with zeros `0 < θ < 1`. For a limiting frequency `p* ∈ {0, θ, 1}` the squared
per-stage reproduction number is `R_{p*}² = (R₀ᵂ)² p* + (R₀ᴹ)² (1 - p*)`.

This module states:

* the uniform persistence threshold: if `R_{p*} > 1` the infected classes persist uniformly, and if
  `R_{p*} < 1` they vanish, along solutions whose frequency tends to `p*`;
* the endemic equilibrium attached to `p*` when `R_{p*} > 1`, written through the unique positive
  root of an explicit quadratic.

The source's numerical values `(R₀ᴹ)² ≈ 2.83` and `(R₀ᵂ)² ≈ 1.08` for its dengue parameters are
not stated: with `K = 65234` from its Table 1 (and `bH` converted to a daily rate) the formulas give
`2.80` and `1.08`, and `2.83` needs a larger `K`, so no single choice of `K` reproduces both.

Source: L. Almeida, J. Bellver-Arnau, Y. Privat and C. Rebelo, "Vector-borne disease outbreak
control via instant releases", Journal of Mathematical Biology 89 (2024), 63,
https://doi.org/10.1007/s00285-024-02159-9 (preprint arXiv:2307.11614): Section 2, equations (4)–(6)
and Theorem 1, with the proof in Appendix B.
-/

@[expose] public section

namespace WantedExt.Biology.WolbachiaDenguePersistenceWanted

open Filter Set
open scoped Topology

/-- The parameters of the dengue model with *Wolbachia*: the constant human population `H`
(birth and death rate `bH`, incubation rate `gH`, recovery rate `sH`), the carrying capacity `K` of
the mosquito population, the wild mosquitoes (death rate `dM`, incubation rate `gM`) and the
*Wolbachia* carriers (death rate `dW`, incubation rate `gW`), and the bite-transmission rates
`bHM` (human to wild mosquito), `bMH` (wild mosquito to human), `bHW` (human to carrier) and `bWH`
(carrier to human). All are positive and `bWH < bHW`.

Source: L. Almeida, J. Bellver-Arnau, Y. Privat and C. Rebelo, "Vector-borne disease outbreak
control via instant releases", J. Math. Biol. 89 (2024), 63,
https://doi.org/10.1007/s00285-024-02159-9; numbering in arXiv:2307.11614, Section 2. -/
structure Parameters where
  /-- The human population `H`. -/
  H : ℝ
  /-- The mosquito carrying capacity `K`. -/
  K : ℝ
  /-- The human birth and death rate. -/
  bH : ℝ
  /-- The human incubation rate. -/
  gH : ℝ
  /-- The human recovery rate. -/
  sH : ℝ
  /-- The wild mosquito death rate. -/
  dM : ℝ
  /-- The wild mosquito incubation rate. -/
  gM : ℝ
  /-- The *Wolbachia* carrier death rate. -/
  dW : ℝ
  /-- The *Wolbachia* carrier incubation rate. -/
  gW : ℝ
  /-- The transmission rate from humans to wild mosquitoes. -/
  bHM : ℝ
  /-- The transmission rate from wild mosquitoes to humans. -/
  bMH : ℝ
  /-- The transmission rate from humans to *Wolbachia* carriers. -/
  bHW : ℝ
  /-- The transmission rate from *Wolbachia* carriers to humans. -/
  bWH : ℝ
  H_pos : 0 < H
  K_pos : 0 < K
  bH_pos : 0 < bH
  gH_pos : 0 < gH
  sH_pos : 0 < sH
  dM_pos : 0 < dM
  gM_pos : 0 < gM
  dW_pos : 0 < dW
  gW_pos : 0 < gW
  bHM_pos : 0 < bHM
  bMH_pos : 0 < bMH
  bHW_pos : 0 < bHW
  bWH_pos : 0 < bWH
  bWH_lt_bHW : bWH < bHW

namespace Parameters

variable (P : Parameters)

/-- The coefficient `aH = (gH + bH)(sH + bH) / (bH gH)` of the human classes. -/
noncomputable def aH : ℝ := (P.gH + P.bH) * (P.sH + P.bH) / (P.bH * P.gH)

/-- The coefficient `aM = (gM + dM) / gM` of the wild mosquito classes. -/
noncomputable def aM : ℝ := (P.gM + P.dM) / P.gM

/-- The coefficient `aW = (gW + dW) / gW` of the *Wolbachia* carrier classes. -/
noncomputable def aW : ℝ := (P.gW + P.dW) / P.gW

/-- The square `(R₀ᴹ)²` of the per-stage reproduction number of the wild mosquitoes,
`bHM bMH K gM gH / (H dM (bH + sH)(gM + dM)(gH + bH))`, with the carrying capacity `K`. -/
noncomputable def R0M2 : ℝ :=
  P.bHM * P.bMH * P.K * P.gM * P.gH /
    (P.H * P.dM * (P.bH + P.sH) * (P.gM + P.dM) * (P.gH + P.bH))

/-- The square `(R₀ᵂ)²` of the per-stage reproduction number of the *Wolbachia* carriers,
`bHW bWH K gW gH / (H dW (bH + sH)(gW + dW)(gH + bH))`. -/
noncomputable def R0W2 : ℝ :=
  P.bHW * P.bWH * P.K * P.gW * P.gH /
    (P.H * P.dW * (P.bH + P.sH) * (P.gW + P.dW) * (P.gH + P.bH))

/-- The squared reproduction number `R_{p*}² = (R₀ᵂ)² p* + (R₀ᴹ)² (1 - p*)` of a population with
*Wolbachia* frequency `p*`; `R_{p*}` is its nonnegative square root, so `R_{p*} > 1` (`< 1`) holds
exactly when `R_{p*}² > 1` (`< 1`). -/
noncomputable def Rsq (pStar : ℝ) : ℝ := P.R0W2 * pStar + P.R0M2 * (1 - pStar)

end Parameters

/-- The state of the infection variables: susceptible, exposed and infectious humans, and exposed
and infectious wild mosquitoes and *Wolbachia* carriers. -/
structure State where
  /-- Susceptible humans. -/
  SH : ℝ
  /-- Exposed humans. -/
  EH : ℝ
  /-- Infectious humans. -/
  IH : ℝ
  /-- Exposed wild mosquitoes. -/
  EM : ℝ
  /-- Infectious wild mosquitoes. -/
  IM : ℝ
  /-- Exposed *Wolbachia* carriers. -/
  EW : ℝ
  /-- Infectious *Wolbachia* carriers. -/
  IW : ℝ

/-- The right-hand side of the infection equations of the model for a *Wolbachia* frequency `p`,
after the high-birth-rate reduction (susceptible mosquitoes eliminated through
`S_M = K (1 - p) - E_M - I_M` and `S_W = K p - E_W - I_W`). -/
noncomputable def vectorField (P : Parameters) (p : ℝ) (s : State) : State where
  SH := P.bH * P.H - P.bMH / P.H * s.IM * s.SH - P.bWH / P.H * s.IW * s.SH - P.bH * s.SH
  EH := P.bMH / P.H * s.IM * s.SH + P.bWH / P.H * s.IW * s.SH - P.gH * s.EH - P.bH * s.EH
  IH := P.gH * s.EH - P.sH * s.IH - P.bH * s.IH
  EM := P.bHM / P.H * (P.K * (1 - p) - s.EM - s.IM) * s.IH - P.gM * s.EM - P.dM * s.EM
  IM := P.gM * s.EM - P.dM * s.IM
  EW := P.bHW / P.H * (P.K * p - s.EW - s.IW) * s.IH - P.gW * s.EW - P.dW * s.EW
  IW := P.gW * s.EW - P.dW * s.IW

/-- The frequency dynamics `p' = f(p)` is bistable with unstable interior zero `θ`: `0 < θ < 1`,
the zeros of `f` in `[0, 1]` are `0`, `θ` and `1`, and `f` is negative on `(0, θ)` and positive on
`(θ, 1)`. -/
def IsBistable (f : ℝ → ℝ) (θ : ℝ) : Prop :=
  0 < θ ∧ θ < 1 ∧ f 0 = 0 ∧ f θ = 0 ∧ f 1 = 0 ∧
    (∀ p ∈ Ioo 0 θ, f p < 0) ∧ ∀ p ∈ Ioo θ 1, 0 < f p

/-- `x` and `p` solve the coupled system on `t ≥ 0`: the infection variables follow
`vectorField P (p t)` and the frequency follows `p' = f(p)`, with derivatives taken from the right
at `t = 0`. -/
def IsSolution (P : Parameters) (f : ℝ → ℝ) (x : ℝ → State) (p : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ici (0 : ℝ),
    HasDerivWithinAt (fun s => (x s).SH) (vectorField P (p t) (x t)).SH (Ici 0) t ∧
    HasDerivWithinAt (fun s => (x s).EH) (vectorField P (p t) (x t)).EH (Ici 0) t ∧
    HasDerivWithinAt (fun s => (x s).IH) (vectorField P (p t) (x t)).IH (Ici 0) t ∧
    HasDerivWithinAt (fun s => (x s).EM) (vectorField P (p t) (x t)).EM (Ici 0) t ∧
    HasDerivWithinAt (fun s => (x s).IM) (vectorField P (p t) (x t)).IM (Ici 0) t ∧
    HasDerivWithinAt (fun s => (x s).EW) (vectorField P (p t) (x t)).EW (Ici 0) t ∧
    HasDerivWithinAt (fun s => (x s).IW) (vectorField P (p t) (x t)).IW (Ici 0) t ∧
    HasDerivWithinAt p (f (p t)) (Ici 0) t

/-- The total number of exposed and infectious hosts and vectors
`E_H + I_H + E_M + I_M + E_W + I_W`. -/
def infected (s : State) : ℝ := s.EH + s.IH + s.EM + s.IM + s.EW + s.IW

/-- All seven infection variables are nonnegative. -/
def IsNonneg (s : State) : Prop :=
  0 ≤ s.SH ∧ 0 ≤ s.EH ∧ 0 ≤ s.IH ∧ 0 ≤ s.EM ∧ 0 ≤ s.IM ∧ 0 ≤ s.EW ∧ 0 ≤ s.IW

/-- **Uniform persistence threshold.** Let the frequency dynamics be bistable with zeros `0`, `θ`
and `1`, and let `p* ∈ {0, θ, 1}`. Consider solutions of the coupled system on `t ≥ 0` whose
initial infection variables are nonnegative, whose initial frequency lies in `[0, 1]` and whose
frequency tends to `p*`.
* If `R_{p*} > 1` (that is `R_{p*}² > 1`) there is `η > 0`, independent of the solution, such that
  every such solution with a positive initial number of exposed or infectious hosts or vectors
  satisfies `liminf (E_H + I_H + E_M + I_M + E_W + I_W) > η`, that is, the total is eventually at
  least some `c > η`.
* If `R_{p*} < 1` the total number of exposed and infectious hosts and vectors tends to `0` along
  every such solution.

The source's proof treats the initial set `ℝ₊⁷ × [0, θ)` for `p* = 0` and calls the other cases
analogous; it does not prove that this set is forward invariant, and the model does not preserve
nonnegativity of the infection variables in general. The statement here is about solutions on
`[0, ∞)` with nonnegative initial data, as the source's. The source's statement writes `E_N, I_N`
for `E_M, I_M` in the sums.

Source: L. Almeida, J. Bellver-Arnau, Y. Privat and C. Rebelo, "Vector-borne disease outbreak
control via instant releases", J. Math. Biol. 89 (2024), 63,
https://doi.org/10.1007/s00285-024-02159-9; numbering in arXiv:2307.11614, Theorem 1. -/
theorem_wanted wolbachia_persistence_threshold (P : Parameters) (f : ℝ → ℝ) (θ : ℝ)
    (hf : IsBistable f θ) (pStar : ℝ) (hp : pStar = 0 ∨ pStar = θ ∨ pStar = 1) :
    (1 < P.Rsq pStar →
      ∃ η : ℝ, 0 < η ∧ ∀ (x : ℝ → State) (p : ℝ → ℝ), IsSolution P f x p →
        IsNonneg (x 0) → p 0 ∈ Icc (0 : ℝ) 1 → Tendsto p atTop (𝓝 pStar) →
        0 < infected (x 0) →
          ∃ c : ℝ, η < c ∧ ∀ᶠ t in atTop, c ≤ infected (x t)) ∧
    (P.Rsq pStar < 1 →
      ∀ (x : ℝ → State) (p : ℝ → ℝ), IsSolution P f x p →
        IsNonneg (x 0) → p 0 ∈ Icc (0 : ℝ) 1 → Tendsto p atTop (𝓝 pStar) →
          Tendsto (fun t => infected (x t)) atTop (𝓝 0))

/-- The quadratic whose positive root gives the endemic equilibrium attached to the frequency `p*`,
`P(Z) = (1 - aH Z)((R₀ᴹ)² dM (1 - p*)(dW + bHW Z) + (R₀ᵂ)² dW p* (dM + bHM Z)) -
(dM + bHM Z)(dW + bHW Z)`, obtained by clearing denominators in the equilibrium equations. Its
constant term is `dM dW (R_{p*}² - 1)` and its leading coefficient is negative. The source prints
the negative of a quadratic with a different pairing of coefficients (in its quadratic term,
`bHM dW` multiplies `(R₀ᴹ)²` and `bHW dM` multiplies `(R₀ᵂ)²`); for `p* = 0` its root does not
satisfy the equilibrium equations, so the polynomial printed in the source is not used. -/
noncomputable def endemicPolynomial (P : Parameters) (pStar Z : ℝ) : ℝ :=
  (1 - P.aH * Z) *
      (P.R0M2 * P.dM * (1 - pStar) * (P.dW + P.bHW * Z) +
        P.R0W2 * P.dW * pStar * (P.dM + P.bHM * Z)) -
    (P.dM + P.bHM * Z) * (P.dW + P.bHW * Z)

/-- The endemic state attached to the frequency `p*` and to a root `r` of the quadratic:
`I_H = H r`, `S_H = H - aH I_H`, `E_H = (sH + bH) I_H / gH`,
`I_M = K (1 - p*) bHM r / (aM (dM + bHM r))`, `E_M = dM I_M / gM`,
`I_W = K p* bHW r / (aW (dW + bHW r))` and `E_W = dW I_W / gW`. -/
noncomputable def endemicState (P : Parameters) (pStar r : ℝ) : State where
  SH := P.H - P.aH * (P.H * r)
  EH := (P.sH + P.bH) / P.gH * (P.H * r)
  IH := P.H * r
  EM := P.dM / P.gM * (P.K / P.aM * (P.bHM * r / (P.dM + P.bHM * r)) * (1 - pStar))
  IM := P.K / P.aM * (P.bHM * r / (P.dM + P.bHM * r)) * (1 - pStar)
  EW := P.dW / P.gW * (P.K / P.aW * (P.bHW * r / (P.dW + P.bHW * r)) * pStar)
  IW := P.K / P.aW * (P.bHW * r / (P.dW + P.bHW * r)) * pStar

/-- **The endemic equilibrium attached to `p*`.** For `p* ∈ {0, θ, 1}` with `R_{p*} > 1`, the
quadratic `endemicPolynomial P p*` has exactly one positive root `r`, it satisfies `aH r < 1`, and
the state `endemicState P p* r` is an equilibrium of the infection equations at the frequency `p*`
in which the human classes `S_H`, `E_H`, `I_H` are positive and the vector classes are nonnegative.
A vector class vanishes exactly when the corresponding frequency factor does (`1 - p*` or `p*`).

The source prints the solution in terms of the positive root of a quadratic `P(Z)`, but the
polynomial it prints is not the one obtained from these equations (see `endemicPolynomial`).

Source: L. Almeida, J. Bellver-Arnau, Y. Privat and C. Rebelo, "Vector-borne disease outbreak
control via instant releases", J. Math. Biol. 89 (2024), 63,
https://doi.org/10.1007/s00285-024-02159-9; numbering in arXiv:2307.11614, Section 2,
equation (4) and the solution below it. -/
theorem_wanted wolbachia_endemic_equilibrium (P : Parameters) (θ : ℝ) (hθ : 0 < θ ∧ θ < 1)
    (pStar : ℝ) (hp : pStar = 0 ∨ pStar = θ ∨ pStar = 1) (hR : 1 < P.Rsq pStar) :
    ∃ r : ℝ, 0 < r ∧ P.aH * r < 1 ∧ endemicPolynomial P pStar r = 0 ∧
      (∀ s : ℝ, 0 < s → endemicPolynomial P pStar s = 0 → s = r) ∧
      vectorField P pStar (endemicState P pStar r) = ⟨0, 0, 0, 0, 0, 0, 0⟩ ∧
      0 < (endemicState P pStar r).SH ∧ 0 < (endemicState P pStar r).EH ∧
      0 < (endemicState P pStar r).IH ∧ 0 ≤ (endemicState P pStar r).EM ∧
      0 ≤ (endemicState P pStar r).IM ∧ 0 ≤ (endemicState P pStar r).EW ∧
      0 ≤ (endemicState P pStar r).IW

end WantedExt.Biology.WolbachiaDenguePersistenceWanted
