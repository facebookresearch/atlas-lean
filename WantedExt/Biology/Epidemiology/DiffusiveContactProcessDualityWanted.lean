/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Path
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Logic.Function.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Defs.Filter

/-!
# Duality of the diffusive contact process with open boundaries

On the chain `Λ_N = {1, …, N}` (formalized as `Fin (n + 1)`, so paper site `1`
is `0` and paper site `N` is `Fin.last n`) each site is healthy (`η_x = 0`) or
infected (`η_x = 1`). The open diffusive contact process (DCP) has generator
`ℒ^DCP = ℒ_- + ℒ^CP + 𝒟 ℒ^SSEP + ℒ_+`: contact infection at rate `λ` per
infected neighbour with recovery at rate `1`, symmetric simple exclusion scaled
by `𝒟`, and reservoir boundaries (site `1` infected at rate `α` / cured at rate
`γ`, site `N` infected at rate `δ` / cured at rate `β`).

Theorem 1 states that the open DCP is dual to a purely absorbing contact
process on `Ω_N^dual = ℕ₀ × {0,1\}^Λ_N × ℕ₀`, with duality function
`D(η,ξ) = (γ/(α+γ))^ξ₀ ∏_x (1-η_x)^ξ_x (β/(β+δ))^ξ_{N+1}` and dual generator
`ℒ^dual = ℒ^CP + 𝒟 ℒ^SSEP + ℒ^dual_- + ℒ^dual_+`, where the dual boundary terms
move an edge particle into the adjacent sink at rate `α + γ` (left) or
`δ + β` (right). The duality holds both in the generator form proved in
§2.4.1 (equivalent to the expectation identity of Definition 1 by
Proposition 3) and as the expectation identity
`E_η[D(η_t,ξ)] = E_ξ[D(η,ξ_t)]` itself. The open DCP is ergodic with a unique
stationary law and is no longer absorbing (the reservoirs reinfect it), while
its dual is absorbing but not ergodic. Since the bulk of the dual empties
almost surely, stationary healthy-set probabilities of the open DCP are
absorption-weighted expectations of the limiting sink counts of the dual
(§2.3, Propositions 1–2).

The dual process is formalized through a finite marker chain: the bulk evolves
as a finite-state chain recording each left/right absorption in a marker, and
the sink counts count the marker transitions along the path. The bulk marginal
is the dual bulk chain and the counts are the sink coordinates, so the derived
path is the paper's dual process.

Sources: Chiara Franceschini, Ellen Saada, Gunter M. Schütz and Sonia Velasco,
"Duality for some models of epidemic spreading", Stochastic Processes and their
Applications 191 (2026), 104773, doi:10.1016/j.spa.2025.104773; numbering as in
arXiv:2408.15613: Section 2, Theorem 1.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.DiffusiveContactProcessDualityWanted

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal Matrix NNReal

/-- A configuration on the chain of `n + 1` sites: `η x ∈ {0, 1}` with `0`
healthy and `1` infected (`Ω_N` in §2.1).

Source: C. Franceschini, E. Saada, G. M. Schütz and S. Velasco, "Duality for some models of
epidemic spreading", Stochastic Processes and their Applications 191 (2026), 104773,
doi:10.1016/j.spa.2025.104773 (numbering of arXiv:2408.15613). -/
abbrev Config (n : ℕ) := Fin (n + 1) → Fin 2

/-- Dual configurations: particles absorbed in the left sink, the bulk
configuration, and particles absorbed in the right sink (`Ω_N^dual` in (2.19)).

Source: C. Franceschini, E. Saada, G. M. Schütz and S. Velasco, "Duality for some models of
epidemic spreading", Stochastic Processes and their Applications 191 (2026), 104773,
doi:10.1016/j.spa.2025.104773 (numbering of arXiv:2408.15613). -/
abbrev DualConfig (n : ℕ) := ℕ × (Fin (n + 1) → Fin 2) × ℕ

/-- Marker states of the dual chain: the bulk configuration together with a
marker recording the most recent absorption (`0` for none or a bulk move,
`1` for a left absorption, `2` for a right absorption). -/
abbrev DualMarker (n : ℕ) := Config n × Fin 3

/-- The occupation number of site `x` as a real number (`η_x` in §2.1).

Source: C. Franceschini, E. Saada, G. M. Schütz and S. Velasco, "Duality for some models of
epidemic spreading", Stochastic Processes and their Applications 191 (2026), 104773,
doi:10.1016/j.spa.2025.104773 (numbering of arXiv:2408.15613). -/
noncomputable def occ {n : ℕ} (η : Config n) (x : Fin (n + 1)) : ℝ :=
  ((η x).val : ℝ)

/-- Flip the occupation at site `x` (`η^x` in (2.3)).

Source: C. Franceschini, E. Saada, G. M. Schütz and S. Velasco, "Duality for some models of
epidemic spreading", Stochastic Processes and their Applications 191 (2026), 104773,
doi:10.1016/j.spa.2025.104773 (numbering of arXiv:2408.15613). -/
def flip {n : ℕ} (η : Config n) (x : Fin (n + 1)) : Config n :=
  Function.update η x (1 - η x)

/-- Move a particle from `x` to `y` (`η^{x,y}` in (2.8)): sets `x` to `0` and
`y` to `1`. It is used only with rate `η_x (1 - η_y)`, i.e. when `η_x = 1` and
`η_y = 0`, where it agrees with (2.8).

Source: C. Franceschini, E. Saada, G. M. Schütz and S. Velasco, "Duality for some models of
epidemic spreading", Stochastic Processes and their Applications 191 (2026), 104773,
doi:10.1016/j.spa.2025.104773 (numbering of arXiv:2408.15613). -/
def move {n : ℕ} (η : Config n) (x y : Fin (n + 1)) : Config n :=
  Function.update (Function.update η x 0) y 1

/-- The duality function `D(η, ξ)` of (2.20)–(2.21):
`(γ/(α+γ))^ξ₀ ∏_x (1-η_x)^ξ_x (β/(β+δ))^ξ_{N+1}`.

Source: C. Franceschini, E. Saada, G. M. Schütz and S. Velasco, "Duality for some models of
epidemic spreading", Stochastic Processes and their Applications 191 (2026), 104773,
doi:10.1016/j.spa.2025.104773 (numbering of arXiv:2408.15613). -/
noncomputable def dualityFun {n : ℕ} (α γ β δ : ℝ) (η : Config n)
    (ξ : DualConfig n) : ℝ :=
  (γ / (α + γ)) ^ ξ.1 * (∏ x, (1 - occ η x) ^ (ξ.2.1 x).val) *
    (β / (β + δ)) ^ ξ.2.2

/-- The total rate at which site `x` flips in the bulk contact process:
recovery at rate `η_x` plus infection at rate `λ(1-η_x)` times the number of
infected neighbours (the rate in (2.2)).

Source: C. Franceschini, E. Saada, G. M. Schütz and S. Velasco, "Duality for some models of
epidemic spreading", Stochastic Processes and their Applications 191 (2026), 104773,
doi:10.1016/j.spa.2025.104773 (numbering of arXiv:2408.15613). -/
noncomputable def cpFlipRate {n : ℕ} (lam : ℝ) (η : Config n)
    (x : Fin (n + 1)) : ℝ :=
  occ η x + lam * (1 - occ η x) *
    (∑ y, if y.val + 1 = x.val ∨ x.val + 1 = y.val then occ η y else 0)

/-- The contact-process generator `ℒ^CP` of (2.2), in uniform neighbour-sum
form: site `x` flips at rate `η_x + λ(1-η_x)∑_{y ~ x} η_y`. For `N ≥ 2` this is
(2.2); for `N = 1` the neighbour sums are empty.

Source: C. Franceschini, E. Saada, G. M. Schütz and S. Velasco, "Duality for some models of
epidemic spreading", Stochastic Processes and their Applications 191 (2026), 104773,
doi:10.1016/j.spa.2025.104773 (numbering of arXiv:2408.15613). -/
noncomputable def cpGen {n : ℕ} (lam : ℝ) (f : Config n → ℝ) (η : Config n) : ℝ :=
  ∑ x, cpFlipRate lam η x * (f (flip η x) - f η)

/-- The SSEP generator `ℒ^SSEP` of (2.6)–(2.7): the sum over bonds `(x, x+1)`
of both jump directions.

Source: C. Franceschini, E. Saada, G. M. Schütz and S. Velasco, "Duality for some models of
epidemic spreading", Stochastic Processes and their Applications 191 (2026), 104773,
doi:10.1016/j.spa.2025.104773 (numbering of arXiv:2408.15613). -/
noncomputable def ssepGen {n : ℕ} (f : Config n → ℝ) (η : Config n) : ℝ :=
  ∑ x, ∑ y, if x.val + 1 = y.val then
    (occ η x * (1 - occ η y) * (f (move η x y) - f η) +
      occ η y * (1 - occ η x) * (f (move η y x) - f η))
  else 0

/-- The left-reservoir generator `ℒ_-` of (2.9): site `1` flips at rate
`α(1-η_1) + γη_1`.

Source: C. Franceschini, E. Saada, G. M. Schütz and S. Velasco, "Duality for some models of
epidemic spreading", Stochastic Processes and their Applications 191 (2026), 104773,
doi:10.1016/j.spa.2025.104773 (numbering of arXiv:2408.15613). -/
noncomputable def leftGen {n : ℕ} (α γ : ℝ) (f : Config n → ℝ)
    (η : Config n) : ℝ :=
  (α * (1 - occ η 0) + γ * occ η 0) * (f (flip η 0) - f η)

/-- The right-reservoir generator `ℒ_+` of (2.10): site `N` flips at rate
`δ(1-η_N) + βη_N`.

Source: C. Franceschini, E. Saada, G. M. Schütz and S. Velasco, "Duality for some models of
epidemic spreading", Stochastic Processes and their Applications 191 (2026), 104773,
doi:10.1016/j.spa.2025.104773 (numbering of arXiv:2408.15613). -/
noncomputable def rightGen {n : ℕ} (β δ : ℝ) (f : Config n → ℝ)
    (η : Config n) : ℝ :=
  (δ * (1 - occ η (Fin.last n)) + β * occ η (Fin.last n)) *
    (f (flip η (Fin.last n)) - f η)

/-- The open-DCP generator `ℒ^DCP = ℒ_- + ℒ^CP + 𝒟ℒ^SSEP + ℒ_+` of (2.11).

Source: C. Franceschini, E. Saada, G. M. Schütz and S. Velasco, "Duality for some models of
epidemic spreading", Stochastic Processes and their Applications 191 (2026), 104773,
doi:10.1016/j.spa.2025.104773 (numbering of arXiv:2408.15613). -/
noncomputable def dcpGen {n : ℕ} (lam D α γ β δ : ℝ) (f : Config n → ℝ)
    (η : Config n) : ℝ :=
  leftGen α γ f η + cpGen lam f η + D * ssepGen f η + rightGen β δ f η

/-- The dual left-boundary generator `ℒ_-^Dual` of (2.23): a particle at site
`1` jumps into the left sink at rate `α + γ`.

Source: C. Franceschini, E. Saada, G. M. Schütz and S. Velasco, "Duality for some models of
epidemic spreading", Stochastic Processes and their Applications 191 (2026), 104773,
doi:10.1016/j.spa.2025.104773 (numbering of arXiv:2408.15613). -/
noncomputable def dualLeftGen {n : ℕ} (α γ : ℝ) (f : DualConfig n → ℝ)
    (ξ : DualConfig n) : ℝ :=
  (α + γ) * ((ξ.2.1 0).val : ℝ) *
    (f (ξ.1 + 1, Function.update ξ.2.1 0 0, ξ.2.2) - f ξ)

/-- The dual right-boundary generator `ℒ_+^Dual` of (2.24): a particle at site
`N` jumps into the right sink at rate `β + δ` (written `(δ + β)` there).

Source: C. Franceschini, E. Saada, G. M. Schütz and S. Velasco, "Duality for some models of
epidemic spreading", Stochastic Processes and their Applications 191 (2026), 104773,
doi:10.1016/j.spa.2025.104773 (numbering of arXiv:2408.15613). -/
noncomputable def dualRightGen {n : ℕ} (β δ : ℝ) (f : DualConfig n → ℝ)
    (ξ : DualConfig n) : ℝ :=
  (β + δ) * ((ξ.2.1 (Fin.last n)).val : ℝ) *
    (f (ξ.1, Function.update ξ.2.1 (Fin.last n) 0, ξ.2.2 + 1) - f ξ)

/-- The dual generator `ℒ^DCP,Dual = ℒ_-^Dual + ℒ^CP + 𝒟ℒ^SSEP + ℒ_+^Dual` of
(2.22): the bulk contact and exclusion generators act on the `{0,1\}` component
with the sink counts fixed.

Source: C. Franceschini, E. Saada, G. M. Schütz and S. Velasco, "Duality for some models of
epidemic spreading", Stochastic Processes and their Applications 191 (2026), 104773,
doi:10.1016/j.spa.2025.104773 (numbering of arXiv:2408.15613). -/
noncomputable def dualGen {n : ℕ} (lam D α γ β δ : ℝ) (f : DualConfig n → ℝ)
    (ξ : DualConfig n) : ℝ :=
  dualLeftGen α γ f ξ + cpGen lam (fun bulk => f (ξ.1, bulk, ξ.2.2)) ξ.2.1 +
    D * ssepGen (fun bulk => f (ξ.1, bulk, ξ.2.2)) ξ.2.1 + dualRightGen β δ f ξ

open Classical in
/-- The jump rate `η → η'` of the open DCP: the sum of
`cpFlipRate λ η x + [x = 1] (α (1 - η_1) + γ η_1) + [x = N] (δ (1 - η_N) + β η_N)` over the
sites `x` with `η' = η^x` (`flip η x`), of `𝒟 η_x (1 - η_{x+1})` over the bonds `(x, x + 1)`
with `η' = move η x (x + 1)`, and of `𝒟 η_{x+1} (1 - η_x)` over the bonds with
`η' = move η (x + 1) x`. -/
noncomputable def dcpJumpRate (n : ℕ) (lam D α γ β δ : ℝ) (η η' : Config n) : ℝ :=
  (∑ x, if η' = flip η x then
      cpFlipRate lam η x
        + (if x = 0 then α * (1 - occ η 0) + γ * occ η 0 else 0)
        + (if x = Fin.last n then
            δ * (1 - occ η (Fin.last n)) + β * occ η (Fin.last n) else 0)
    else 0)
  + (∑ x, ∑ y, if x.val + 1 = y.val ∧ η' = move η x y then
      D * (occ η x * (1 - occ η y)) else 0)
  + (∑ x, ∑ y, if x.val + 1 = y.val ∧ η' = move η y x then
      D * (occ η y * (1 - occ η x)) else 0)

open Classical in
/-- The rate matrix of the open DCP: off the diagonal the jump rates `dcpJumpRate`, on the
diagonal minus the total rate out. -/
noncomputable def dcpRateMatrix (n : ℕ) (lam D α γ β δ : ℝ) :
    Matrix (Config n) (Config n) ℝ :=
  fun η η' => if η' = η then
    -∑ η'' ∈ univ.erase η, dcpJumpRate n lam D α γ β δ η η'' else
    dcpJumpRate n lam D α γ β δ η η'

open Classical in
/-- The jump rate `s → s'` of the dual marker chain from `s = (b, m)`: the sum of
`cpFlipRate λ b x` over the sites `x` with `s' = (flip b x, 0)`, of `𝒟 b_x (1 - b_{x+1})` over
the bonds `(x, x + 1)` with `s' = (move b x (x + 1), 0)` and of `𝒟 b_{x+1} (1 - b_x)` over the
bonds with `s' = (move b (x + 1) x, 0)`, plus `(α + γ) b_1` if `s'` is `b` with site `1` emptied
and marker `1`, plus `(β + δ) b_N` if `s'` is `b` with site `N` emptied and marker `2`. -/
noncomputable def dualMarkerJumpRate (n : ℕ) (lam D α γ β δ : ℝ)
    (s s' : DualMarker n) : ℝ :=
  (∑ x, if s' = (flip s.1 x, 0) then cpFlipRate lam s.1 x else 0)
  + (∑ x, ∑ y, if x.val + 1 = y.val ∧ s' = (move s.1 x y, 0) then
      D * (occ s.1 x * (1 - occ s.1 y)) else 0)
  + (∑ x, ∑ y, if x.val + 1 = y.val ∧ s' = (move s.1 y x, 0) then
      D * (occ s.1 y * (1 - occ s.1 x)) else 0)
  + (if s' = (Function.update s.1 0 0, 1) then (α + γ) * occ s.1 0 else 0)
  + (if s' = (Function.update s.1 (Fin.last n) 0, 2) then
      (β + δ) * occ s.1 (Fin.last n) else 0)

open Classical in
/-- The rate matrix of the dual marker chain: off the diagonal the jump rates
`dualMarkerJumpRate`, on the diagonal minus the total rate out. -/
noncomputable def dualMarkerRateMatrix (n : ℕ) (lam D α γ β δ : ℝ) :
    Matrix (DualMarker n) (DualMarker n) ℝ :=
  fun s s' => if s' = s then
    -∑ s'' ∈ univ.erase s, dualMarkerJumpRate n lam D α γ β δ s s'' else
    dualMarkerJumpRate n lam D α γ β δ s s'

open Classical in
/-- The jump rate `ξ → ξ'` of the dual process on `Ω_N^dual` from `ξ = (ℓ, b, r)`: the sum of
`cpFlipRate λ b x` over the sites `x` with `ξ' = (ℓ, flip b x, r)`, of `𝒟 b_x (1 - b_{x+1})`
over the bonds `(x, x + 1)` with `ξ' = (ℓ, move b x (x + 1), r)` and of `𝒟 b_{x+1} (1 - b_x)`
over the bonds with `ξ' = (ℓ, move b (x + 1) x, r)`, plus `(α + γ) b_1` if
`ξ' = (ℓ + 1, b with site 1 emptied, r)`, plus `(β + δ) b_N` if
`ξ' = (ℓ, b with site N emptied, r + 1)`. -/
noncomputable def dualJumpRate (n : ℕ) (lam D α γ β δ : ℝ)
    (ξ ξ' : DualConfig n) : ℝ :=
  (∑ x, if ξ' = (ξ.1, flip ξ.2.1 x, ξ.2.2) then cpFlipRate lam ξ.2.1 x else 0)
  + (∑ x, ∑ y, if x.val + 1 = y.val ∧ ξ' = (ξ.1, move ξ.2.1 x y, ξ.2.2) then
      D * (occ ξ.2.1 x * (1 - occ ξ.2.1 y)) else 0)
  + (∑ x, ∑ y, if x.val + 1 = y.val ∧ ξ' = (ξ.1, move ξ.2.1 y x, ξ.2.2) then
      D * (occ ξ.2.1 y * (1 - occ ξ.2.1 x)) else 0)
  + (if ξ' = (ξ.1 + 1, Function.update ξ.2.1 0 0, ξ.2.2) then
      (α + γ) * occ ξ.2.1 0 else 0)
  + (if ξ' = (ξ.1, Function.update ξ.2.1 (Fin.last n) 0, ξ.2.2 + 1) then
      (β + δ) * occ ξ.2.1 (Fin.last n) else 0)

open Classical in
/-- The rate matrix of the dual process on `Ω_N^dual`: off the diagonal the
jump rates, on the diagonal minus the total rate out (an unconditional sum;
each row has finitely many nonzero entries). -/
noncomputable def dualRateMatrix (n : ℕ) (lam D α γ β δ : ℝ) :
    Matrix (DualConfig n) (DualConfig n) ℝ :=
  fun ξ ξ' => if ξ' = ξ then -∑' ξ'', dualJumpRate n lam D α γ β δ ξ ξ'' else
    dualJumpRate n lam D α γ β δ ξ ξ'

/-- A probability law `π` on configurations is stationary for `Q` if `π ᵥ* Q = 0`. -/
def IsDcpStationaryLaw (n : ℕ) (Q : Matrix (Config n) (Config n) ℝ)
    (π : Config n → ℝ) : Prop :=
  (∀ η, 0 ≤ π η) ∧ (∑ η, π η = 1) ∧ (π ᵥ* Q = 0)

/-- A probability law `π` on dual configurations is stationary for `Qd` if
`∑' ξ, π ξ * Qd ξ ξ' = 0` for every `ξ'`. -/
def IsDualStationaryLaw (n : ℕ) (Qd : Matrix (DualConfig n) (DualConfig n) ℝ)
    (π : DualConfig n → ℝ) : Prop :=
  (∀ ξ, 0 ≤ π ξ) ∧ (∑' ξ, π ξ = 1) ∧ (∀ ξ', ∑' ξ, π ξ * Qd ξ ξ' = 0)

/-- The dual started from one particle on each site of `A` and empty sinks. -/
def dualStartConfig (n : ℕ) (A : Finset (Fin (n + 1))) : DualConfig n :=
  (0, fun x => if x ∈ A then 1 else 0, 0)

open scoped Classical in
/-- The epoch index at time `t`: the `k` with `T k ≤ t < T (k + 1)` for the
jump times of the marker chain started from bulk `b`, and `0` when there is no such `k`. -/
noncomputable def dualEpoch (n : ℕ) (Qd : Matrix (DualMarker n) (DualMarker n) ℝ)
    (b : Config n) (ω : ℕ → (DualMarker n → DualMarker n) × ℝ) (t : ℝ≥0) : ℕ :=
  if h : ∃ k, (t : ℝ≥0∞) < ctmcJumpTime Qd (b, 0) ω (k + 1) then Nat.find h else 0

/-- The left sink count at time `t`: the number of completed marker transitions
into marker `1` (left absorptions) along the jump chain. -/
noncomputable def dualLeftCount (n : ℕ) (Qd : Matrix (DualMarker n) (DualMarker n) ℝ)
    (b : Config n) (ω : ℕ → (DualMarker n → DualMarker n) × ℝ) (t : ℝ≥0) : ℕ :=
  ((Finset.range (dualEpoch n Qd b ω t)).filter (fun k =>
    (ctmcJumpChain (b, 0) ω k).2 ≠ 1 ∧
    (ctmcJumpChain (b, 0) ω (k + 1)).2 = 1)).card

/-- The right sink count at time `t`: the number of completed marker transitions
into marker `2` (right absorptions) along the jump chain. -/
noncomputable def dualRightCount (n : ℕ)
    (Qd : Matrix (DualMarker n) (DualMarker n) ℝ)
    (b : Config n) (ω : ℕ → (DualMarker n → DualMarker n) × ℝ) (t : ℝ≥0) : ℕ :=
  ((Finset.range (dualEpoch n Qd b ω t)).filter (fun k =>
    (ctmcJumpChain (b, 0) ω k).2 ≠ 2 ∧
    (ctmcJumpChain (b, 0) ω (k + 1)).2 = 2)).card

/-- The dual path `(ξ_t)` of §2.3: the initial sinks plus the absorption counts
up to time `t`, and the bulk of the marker chain.

Source: C. Franceschini, E. Saada, G. M. Schütz and S. Velasco, "Duality for some models of
epidemic spreading", Stochastic Processes and their Applications 191 (2026), 104773,
doi:10.1016/j.spa.2025.104773 (numbering of arXiv:2408.15613). -/
noncomputable def dualPath (n : ℕ) (Qd : Matrix (DualMarker n) (DualMarker n) ℝ)
    (ξ : DualConfig n) (ω : ℕ → (DualMarker n → DualMarker n) × ℝ) (t : ℝ≥0) :
    DualConfig n :=
  (ξ.1 + dualLeftCount n Qd ξ.2.1 ω t, (ctmcPath Qd (ξ.2.1, 0) ω t).1,
    ξ.2.2 + dualRightCount n Qd ξ.2.1 ω t)

/-- The limiting left sink count `ξ₀(∞)`: the supremum over time of the left sink count, in
`[0, ∞]`. -/
noncomputable def dualLeftLimit (n : ℕ)
    (Qd : Matrix (DualMarker n) (DualMarker n) ℝ)
    (ξ : DualConfig n) (ω : ℕ → (DualMarker n → DualMarker n) × ℝ) : ℝ≥0∞ :=
  ⨆ t : ℝ≥0, ((dualPath n Qd ξ ω t).1 : ℝ≥0∞)

/-- The limiting right sink count `ξ_{N+1}(∞)`: the supremum over time of the right sink
count, in `[0, ∞]`. -/
noncomputable def dualRightLimit (n : ℕ)
    (Qd : Matrix (DualMarker n) (DualMarker n) ℝ)
    (ξ : DualConfig n) (ω : ℕ → (DualMarker n → DualMarker n) × ℝ) : ℝ≥0∞ :=
  ⨆ t : ℝ≥0, ((dualPath n Qd ξ ω t).2.2 : ℝ≥0∞)

/-- **Duality of the open diffusive contact process** (Theorem 1). Let
`N = n + 1 ≥ 1`, `λ > 0`, `𝒟 > 0` (the source allows `𝒟 ≥ 0`) and
`α, γ, β, δ > 0` as in §2.1. Then: the open-DCP generator applied to `D(·, ξ)`
equals the dual generator applied to `D(η, ·)` (the equation proved in
§2.4.1); the processes are dual, `E_η[D(η_t,ξ)] = E_ξ[D(η,ξ_t)]`; the open DCP
is ergodic (a unique stationary law, attracting from every start) and has no
absorbing state; every dual configuration with empty bulk is absorbing while
the dual has no unique stationary law; the dual bulk empties almost surely from
every start; and the stationary probability that all sites of `A` are healthy
is the expected limiting sink weight for the dual started from one particle on
each site of `A` and empty sinks.

Source: Franceschini, Saada, Schütz and Velasco (2026), Theorem 1 and §2.3,
doi:10.1016/j.spa.2025.104773. -/
theorem_wanted dcp_duality (n : ℕ) (lam D α γ β δ : ℝ)
    (hlam : 0 < lam) (hD : 0 < D)
    (hα : 0 < α) (hγ : 0 < γ) (hβ : 0 < β) (hδ : 0 < δ)
    (hQ : IsRateMatrix (dcpRateMatrix n lam D α γ β δ))
    (hQd : IsRateMatrix (dualMarkerRateMatrix n lam D α γ β δ)) :
    (∀ (η : Config n) (ξ : DualConfig n),
      dcpGen lam D α γ β δ (fun η' => dualityFun α γ β δ η' ξ) η =
      dualGen lam D α γ β δ (fun ξ' => dualityFun α γ β δ η ξ') ξ)
    ∧ (∀ (t : ℝ≥0) (η : Config n) (ξ : DualConfig n),
      (∫ ω, dualityFun α γ β δ
          (ctmcPath (dcpRateMatrix n lam D α γ β δ) η ω t) ξ
        ∂(ctmcInputMeasure hQ))
      = ∫ ω, dualityFun α γ β δ η
          (dualPath n (dualMarkerRateMatrix n lam D α γ β δ) ξ ω t)
        ∂(ctmcInputMeasure hQd))
    ∧ (∃! π : Config n → ℝ,
      IsDcpStationaryLaw n (dcpRateMatrix n lam D α γ β δ) π
      ∧ ∀ (η j : Config n), Tendsto
        (fun t : ℝ≥0 => ctmcTransition (dcpRateMatrix n lam D α γ β δ) (t : ℝ) η j)
        atTop (𝓝 (π j)))
    ∧ (∀ η : Config n, ∃ η' : Config n,
      η' ≠ η ∧ 0 < dcpRateMatrix n lam D α γ β δ η η')
    ∧ (∀ ξ : DualConfig n, (∀ x, ξ.2.1 x = 0) →
        ∀ ξ' : DualConfig n, ξ' ≠ ξ → dualRateMatrix n lam D α γ β δ ξ ξ' = 0)
    ∧ ¬∃! π : DualConfig n → ℝ,
        IsDualStationaryLaw n (dualRateMatrix n lam D α γ β δ) π
    ∧ (∀ ξ : DualConfig n, ∀ᵐ ω ∂(ctmcInputMeasure hQd),
        ∀ᶠ t : ℝ≥0 in atTop, ∀ x,
          (dualPath n (dualMarkerRateMatrix n lam D α γ β δ) ξ ω t).2.1 x = 0)
    ∧ (∀ π : Config n → ℝ,
      IsDcpStationaryLaw n (dcpRateMatrix n lam D α γ β δ) π →
        ∀ A : Finset (Fin (n + 1)),
          ENNReal.ofReal
            (∑ η ∈ Finset.univ.filter (fun η => ∀ x ∈ A, η x = 0), π η)
          = ∫⁻ ω, (ENNReal.ofReal (γ / (α + γ))
              ^ ENNReal.toReal (dualLeftLimit n
                (dualMarkerRateMatrix n lam D α γ β δ) (dualStartConfig n A) ω)
            * ENNReal.ofReal (β / (β + δ))
              ^ ENNReal.toReal (dualRightLimit n
                (dualMarkerRateMatrix n lam D α γ β δ) (dualStartConfig n A) ω))
            ∂(ctmcInputMeasure hQd))

end WantedExt.Biology.Epidemiology.DiffusiveContactProcessDualityWanted
