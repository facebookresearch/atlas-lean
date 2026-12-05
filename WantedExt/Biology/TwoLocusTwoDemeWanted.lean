/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Linkage

/-!
# Two-locus two-deme migration–selection dynamics

Two diallelic loci `A` (alleles `A₁, A₂`) and `B` (alleles `B₁, B₂`) in a diploid
population divided into two demes. Demes are indexed by `Bool`: `true` is deme 1
and `false` is deme 2, so the other deme `k*` is `!k`. A gamete is
`g : Bool × Bool` as in `MathlibExt.Biology.PopulationGenetics.Linkage`
(`true` = `A₁` at the first locus, `true` = `B₁` at the second), and a diploid
genotype is a pair of gametes.

The gamete-frequency vector field is defined from the Malthusian fitness scheme:
marginal and mean fitnesses, recombination at rate `ρ`, and migration. The main
result says its `(p, q, D)` projection equals the right-hand sides of (2.7).

## Main declarations

* `Params`: selection coefficients `α`, `β`, migration rates `m` and
  recombination rate `ρ`, with `ρ ≥ 0`, `m ≥ 0` and the local-adaptation sign
  pattern `α₁ > 0 > α₂`, `β₁ > 0 > β₂`.
* `State`: per-deme frequencies `p` of `A₁`, `q` of `B₁`, and disequilibria `D`.
* `fitness`: the additive Malthusian fitness scheme (2.1).
* `gameteLaw`, `IsState`: the four gamete frequencies and the state space where
  they are nonnegative.
* `margFit`, `meanFit`, `gameteField`: marginal fitness, mean fitness, and the
  gamete-frequency vector field (2.5).
* `pDot`, `qDot`, `dDot`: time derivatives of `(p, q, D)` induced by the gamete
  field.
* `twoLocusTwoDeme_gamete_projection`: the induced derivatives equal (2.7) on
  the state space.
-/

@[expose] public section

namespace WantedExt.Biology.TwoLocusTwoDemeWanted

open MathlibExt.Biology.PopulationGenetics.Linkage

/-- **Parameters of the two-locus two-deme model.** Selection coefficients `α`
and `β` and migration rates `m`, one value per deme (`true` = deme 1,
`false` = deme 2), and the recombination rate `ρ`. Deme `k` receives migrants
from the other deme `!k` at rate `m k`. The sign pattern says `A₁` and `B₁` are
locally adapted to deme 1 and `A₂`, `B₂` to deme 2. -/
structure Params where
  /-- Selection coefficient of locus `A` in each deme. -/
  α : Bool → ℝ
  /-- Selection coefficient of locus `B` in each deme. -/
  β : Bool → ℝ
  /-- Migration rate into each deme from the other deme. -/
  m : Bool → ℝ
  /-- Recombination rate between the two loci. -/
  ρ : ℝ
  /-- The recombination rate is nonnegative. -/
  ρ_nonneg : 0 ≤ ρ
  /-- Migration rates are nonnegative. -/
  m_nonneg : ∀ k, 0 ≤ m k
  /-- `α₁ > 0 > α₂`: `A₁` is favoured in deme 1, `A₂` in deme 2. -/
  α_sign : 0 < α true ∧ α false < 0
  /-- `β₁ > 0 > β₂`: `B₁` is favoured in deme 1, `B₂` in deme 2. -/
  β_sign : 0 < β true ∧ β false < 0

/-- **State of the two-locus two-deme model.** Per-deme frequencies `p` of `A₁`
and `q` of `B₁`, and per-deme linkage disequilibria `D`. -/
structure State where
  /-- Frequency of `A₁` in each deme. -/
  p : Bool → ℝ
  /-- Frequency of `B₁` in each deme. -/
  q : Bool → ℝ
  /-- Linkage disequilibrium in each deme. -/
  D : Bool → ℝ

/-- Number of `A₁` alleles carried by the diploid genotype `(g₁, g₂)`, as a real:
one per gamete whose first-locus allele is `A₁`. -/
def dosageFst (g₁ g₂ : Bool × Bool) : ℝ :=
  (if g₁.1 then 1 else 0) + (if g₂.1 then 1 else 0)

/-- Number of `B₁` alleles carried by the diploid genotype `(g₁, g₂)`, as a real:
one per gamete whose second-locus allele is `B₁`. -/
def dosageSnd (g₁ g₂ : Bool × Bool) : ℝ :=
  (if g₁.2 then 1 else 0) + (if g₂.2 then 1 else 0)

/-- Malthusian fitness in deme `k` of the diploid genotype `(g₁, g₂)`, additive
within and between loci: `α · (dosage of A₁ - 1) + β · (dosage of B₁ - 1)`, i.e.
`α + β` on `A₁A₁ B₁B₁`, `α` on `A₁A₁ B₁B₂`, `α - β` on `A₁A₁ B₂B₂`,
`β` on `A₁A₂ B₁B₁`, `0` on `A₁A₂ B₁B₂`, `-β` on `A₁A₂ B₂B₂`,
`-α + β` on `A₂A₂ B₁B₁`, `-α` on `A₂A₂ B₁B₂`, `-α - β` on `A₂A₂ B₂B₂`. -/
def fitness (P : Params) (k : Bool) (gg : (Bool × Bool) × (Bool × Bool)) : ℝ :=
  P.α k * (dosageFst gg.1 gg.2 - 1) + P.β k * (dosageSnd gg.1 gg.2 - 1)

/-- The four gamete frequencies in deme `k` determined by the allele frequencies
and the disequilibrium: `x_{A₁B₁} = pq + D`, `x_{A₁B₂} = p(1-q) - D`,
`x_{A₂B₁} = (1-p)q - D`, `x_{A₂B₂} = (1-p)(1-q) + D`. In particular
`D = x_{A₁B₁} - pq`. -/
def gameteLaw (s : State) (k : Bool) : Bool × Bool → ℝ
  | (true, true) => s.p k * s.q k + s.D k
  | (true, false) => s.p k * (1 - s.q k) - s.D k
  | (false, true) => (1 - s.p k) * s.q k - s.D k
  | (false, false) => (1 - s.p k) * (1 - s.q k) + s.D k

/-- The state space: states whose four gamete frequencies are nonnegative in
each deme, with the disequilibrium coordinate agreeing with `linkageDiseq` of
the gamete law (an identity on this parametrization, recorded so the state
space refers to the same constant). -/
def IsState (s : State) : Prop :=
  (∀ k g, 0 ≤ gameteLaw s k g) ∧ ∀ k, linkageDiseq (gameteLaw s k) = s.D k

/-- Per-deme gamete frequencies: `X k g` is the frequency of gamete `g` in
deme `k`. -/
abbrev GameteState := Bool → (Bool × Bool → ℝ)

/-- Marginal Malthusian fitness of gamete `g` in deme `k`:
`∑ h, X k h * fitness k (g, h)`, the fitness of `g` averaged over the gamete
it pairs with under random mating. -/
def margFit (P : Params) (X : GameteState) (k : Bool) (g : Bool × Bool) : ℝ :=
  ∑ h, X k h * fitness P k (g, h)

/-- Mean Malthusian fitness in deme `k`:
`∑ g, X k g * margFit P X k g`. -/
def meanFit (P : Params) (X : GameteState) (k : Bool) : ℝ :=
  ∑ g, X k g * margFit P X k g

/-- Gamete-frequency vector field: at gamete frequencies `X`, the time derivative
of `X k g` is the selection term `X k g * (margFit - meanFit)`, plus the
recombination term `-sgn(g) * ρ * D_k` where `sgn` is `+1` on coupling gametes
(`A₁B₁`, `A₂B₂`) and `-1` on repulsion gametes (`A₁B₂`, `A₂B₁`), plus the
migration term `m k * (X (!k) g - X k g)`. -/
def gameteField (P : Params) (X : GameteState) (k : Bool) (g : Bool × Bool) : ℝ :=
  X k g * (margFit P X k g - meanFit P X k) -
    (if g.1 = g.2 then (1 : ℝ) else -1) * P.ρ * linkageDiseq (X k) +
    P.m k * (X (!k) g - X k g)

/-- Time derivative of the `A₁` frequency `p k` induced by the gamete field:
the sum of the field over gametes carrying `A₁`. For a trajectory `X(t)` with
`Ẋ = gameteField`, `d/dt p k = pDot`. -/
def pDot (P : Params) (X : GameteState) (k : Bool) : ℝ :=
  alleleFreqFst (gameteField P X k) true

/-- Time derivative of the `B₁` frequency `q k` induced by the gamete field:
the sum of the field over gametes carrying `B₁`. For a trajectory `X(t)` with
`Ẋ = gameteField`, `d/dt q k = qDot`. -/
def qDot (P : Params) (X : GameteState) (k : Bool) : ℝ :=
  alleleFreqSnd (gameteField P X k) true

/-- Time derivative of the disequilibrium `D k` induced by the gamete field,
via `D = x_{A₁B₁} - p q`: `V_{A₁B₁} - (V_p q + p V_q)` where `V` is the gamete
field and `V_p`, `V_q` its allele-frequency projections. For a trajectory `X(t)`
with `Ẋ = gameteField`, `d/dt D k = dDot`. -/
def dDot (P : Params) (X : GameteState) (k : Bool) : ℝ :=
  gameteField P X k (true, true) -
    (pDot P X k * alleleFreqSnd (X k) true +
      alleleFreqFst (X k) true * qDot P X k)

/-- **Two-locus two-deme migration–selection dynamics.** In a diploid population
divided into two demes with recombination rate `ρ ≥ 0` and migration rates
`m_k ≥ 0`, let `p_k`, `q_k` be the frequencies of `A₁`, `B₁` in deme `k` and
`D_k = x_{A₁B₁,k} - p_k q_k` the linkage disequilibrium. With Malthusian
fitnesses additive within and between loci (`α_k + β_k` on `A₁A₁ B₁B₁` down to
`-α_k - β_k` on `A₂A₂ B₂B₂`, `α₁ > 0 > α₂`, `β₁ > 0 > β₂`), the `(p, q, D)`
projection of the gamete-frequency vector field defined from those fitnesses
equals, on states with nonnegative gamete frequencies,
`ṗ_k = α_k p_k (1 - p_k) + β_k D_k + m_k (p_{k*} - p_k)`,
`q̇_k = β_k q_k (1 - q_k) + α_k D_k + m_k (q_{k*} - q_k)` and
`Ḋ_k = [α_k (1 - 2p_k) + β_k (1 - 2q_k) - ρ] D_k
+ m_k [(D_{k*} - D_k) + (p_{k*} - p_k)(q_{k*} - q_k)]`
for `k = 1, 2`. Hence a gamete-frequency trajectory evolving by that field has
`(p, q, D)` coordinates evolving by these equations.

Source: A. Akerman and R. Bürger, "The consequences of gene flow for local
adaptation and differentiation: a two-locus two-deme model", Journal of
Mathematical Biology 68 (2014), Section 2, fitness scheme (2.1), assumption
(2.3a) and dynamics (2.7), https://doi.org/10.1007/s00285-013-0660-z. -/
public theorem_wanted twoLocusTwoDeme_gamete_projection (P : Params) (s : State)
    (k : Bool) (hs : IsState s) :
    pDot P (fun j => gameteLaw s j) k =
      P.α k * s.p k * (1 - s.p k) + P.β k * s.D k +
        P.m k * (s.p (!k) - s.p k) ∧
    qDot P (fun j => gameteLaw s j) k =
      P.β k * s.q k * (1 - s.q k) + P.α k * s.D k +
        P.m k * (s.q (!k) - s.q k) ∧
    dDot P (fun j => gameteLaw s j) k =
      (P.α k * (1 - 2 * s.p k) + P.β k * (1 - 2 * s.q k) - P.ρ) * s.D k +
        P.m k * ((s.D (!k) - s.D k) + (s.p (!k) - s.p k) * (s.q (!k) - s.q k))

end WantedExt.Biology.TwoLocusTwoDemeWanted
