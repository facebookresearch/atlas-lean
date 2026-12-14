/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Economics.Consumer.DemandUniqueness
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Economies with endogenous choice of suppliers

Acemoglu and Azar's static model of endogenous production networks. Each of `n` industries
chooses a set of suppliers `S`, which determines the productivity `A i S` of the technology it
uses, and produces from labor and the goods of its suppliers. Industries bear ad valorem
distortions `μ i`, of which a fraction `λ i` (`rebate i`) of the revenue is rebated to a
representative household that supplies one unit of labor. With the wage as numeraire, prices equal
distorted unit costs, each industry chooses the supplier set of least unit cost, and an equilibrium
also requires household utility maximization, cost minimization and market clearing. The supplier
sets of an equilibrium form the equilibrium production network.

## Main definitions

* `Economy`: technologies, productivities, utility, distortions and rebate fractions.
* `Economy.Assumption1`, `Economy.Assumption2`: the source's assumptions on technologies and
  utility.
* `Economy.unitCost`: the unit cost `K i S a P` of industry `i` with suppliers `S`.
* `Economy.IsEquilibrium`: an equilibrium `(P, S, C, L, X, Y)`, whose `S` is the equilibrium
  production network.

## References

* [D. Acemoglu and P. D. Azar, *Endogenous Production Networks*
  (§2.1–2.3, Assumptions 1–2, Definition 1)][acemoglu2020endogenous]
-/

@[expose] public section

namespace Domains.Economics.EndogenousProductionNetworks

/-- An economy with endogenous choice of suppliers, with `n` industries each producing one good
and productivity vectors in `ℝ^ℓ`. Industry `i` with supplier set `S` (a set of industries),
technology productivity `a`, labor `L` and intermediate inputs `X` (`X j` of the good of industry
`j`) produces `F i S a L X`; the technology that uses the inputs in `S` has productivity `A i S`.
The representative household has utility `u` over consumption vectors. Industry `i` bears a
distortion `μ i ≥ 0`, an ad valorem wedge on its marginal cost, and a fraction `rebate i ∈ [0, 1]`
of the revenue its distortion generates is rebated to the household.

Source: [D. Acemoglu and P. D. Azar, *Endogenous Production Networks*
(§2.1)][acemoglu2020endogenous]. -/
structure Economy (n ℓ : ℕ) where
  /-- The technology of each industry. -/
  F : Fin n → Finset (Fin n) → (Fin ℓ → ℝ) → ℝ → (Fin n → ℝ) → ℝ
  /-- The productivity of the technology of industry `i` that uses the inputs in `S`. -/
  A : Fin n → Finset (Fin n) → Fin ℓ → ℝ
  /-- The utility of the representative household. -/
  u : (Fin n → ℝ) → ℝ
  /-- The distortion of each industry. -/
  μ : Fin n → ℝ
  /-- The fraction of the revenue from each industry's distortion rebated to the household. -/
  rebate : Fin n → ℝ
  μ_nonneg : ∀ i, 0 ≤ μ i
  rebate_mem : ∀ i, rebate i ∈ Set.Icc (0 : ℝ) 1

namespace Economy

variable {n ℓ : ℕ}

/-- A labor amount `L` and intermediate inputs `X` form an input bundle for the supplier set `S`
when they are nonnegative and only industries in `S` supply inputs (`X j = 0` for `j ∉ S`).

Source: [D. Acemoglu and P. D. Azar, *Endogenous Production Networks*
(§2.1)][acemoglu2020endogenous]. -/
def IsInputBundle (S : Finset (Fin n)) (L : ℝ) (X : Fin n → ℝ) : Prop :=
  0 ≤ L ∧ (∀ j, 0 ≤ X j) ∧ ∀ j ∉ S, X j = 0

/-- An input bundle for the supplier set `S` is positive when it has positive labor and a positive
input from every industry in `S`. The source writes `X_i > 0`; it is read here as a positive input
from every supplier.

Source: [D. Acemoglu and P. D. Azar, *Endogenous Production Networks*
(§2.1, Assumption 1)][acemoglu2020endogenous]. -/
def IsPositiveBundle (S : Finset (Fin n)) (L : ℝ) (X : Fin n → ℝ) : Prop :=
  IsInputBundle S L X ∧ 0 < L ∧ ∀ j ∈ S, 0 < X j

/-- Assumption 1 of the source on the technologies of an economy: for every industry `i` and
supplier set `S`, the technology `F i S` does not depend on the inputs of industries outside `S`;
for each productivity it is strictly quasi-concave in the input bundle, on positive bundles; it has
constant returns to scale in the input bundle; it is increasing in productivity, labor and inputs
together and continuous in them; and it is strictly increasing in productivity at positive bundles,
productivities being ordered coordinatewise, with `a < a'` when `a ≤ a'` and `a ≠ a'`. Labor is
essential, `F i S a 0 X = 0`, and the productivity of using no inputs, `A i ∅`, is positive in the
source's vector order: nonnegative, with a positive coordinate. The source states strict
quasi-concavity without a domain; on input bundles without labor, where labor essentiality makes
the technology vanish, it cannot hold, so it is required here on positive bundles.

Source: [D. Acemoglu and P. D. Azar, *Endogenous Production Networks*
(§2.1, Assumption 1)][acemoglu2020endogenous]. -/
def Assumption1 (E : Economy n ℓ) : Prop :=
  ∀ i S,
    (∀ a L X X', (∀ j ∈ S, X j = X' j) → E.F i S a L X = E.F i S a L X') ∧
    (∀ a, MathlibExt.Economics.Consumer.StrictQuasiconcaveOn
      {p : ℝ × (Fin n → ℝ) | IsPositiveBundle S p.1 p.2} fun p => E.F i S a p.1 p.2) ∧
    (∀ a L X, IsInputBundle S L X → ∀ t : ℝ, 0 < t →
      E.F i S a (t * L) (t • X) = t * E.F i S a L X) ∧
    (∀ a a' L L' X X', IsInputBundle S L X → IsInputBundle S L' X' → a ≤ a' → L ≤ L' → X ≤ X' →
      E.F i S a L X ≤ E.F i S a' L' X') ∧
    ContinuousOn (fun p : (Fin ℓ → ℝ) × ℝ × (Fin n → ℝ) => E.F i S p.1 p.2.1 p.2.2)
      {p | IsInputBundle S p.2.1 p.2.2} ∧
    (∀ a a' L X, IsPositiveBundle S L X → a < a' → E.F i S a L X < E.F i S a' L X) ∧
    (∀ a X, E.F i S a 0 X = 0) ∧
    0 < E.A i ∅

/-- Assumption 2 of the source on the utility `u` of an economy: `u` is continuous on the
nonnegative consumption vectors, differentiable at the positive ones, increasing and strictly
quasi-concave on the nonnegative ones, and all goods are normal: at positive prices, a utility
maximizing nonnegative consumption vector within a larger budget is at least as large in every
good. The source states differentiability without a domain; it is required here at positive
vectors.

Source: [D. Acemoglu and P. D. Azar, *Endogenous Production Networks*
(§2.1, Assumption 2)][acemoglu2020endogenous]. -/
def Assumption2 (E : Economy n ℓ) : Prop :=
  ContinuousOn E.u {C | ∀ i, 0 ≤ C i} ∧
    DifferentiableOn ℝ E.u {C | ∀ i, 0 < C i} ∧
    (∀ C C' : Fin n → ℝ, (∀ i, 0 ≤ C i) → C ≤ C' → E.u C ≤ E.u C') ∧
    MathlibExt.Economics.Consumer.StrictQuasiconcaveOn {C | ∀ i, 0 ≤ C i} E.u ∧
    ∀ (P : Fin n → ℝ) (I I' : ℝ) (C C' : Fin n → ℝ), (∀ i, 0 < P i) → I ≤ I' →
      MathlibExt.Economics.Consumer.IsMarshallianDemand E.u {C | ∀ i, 0 ≤ C i} P I C →
      MathlibExt.Economics.Consumer.IsMarshallianDemand E.u {C | ∀ i, 0 ≤ C i} P I' C' → C ≤ C'

/-- The unit cost `K i S a P` of industry `i` with supplier set `S`, productivity `a` and prices
`P` (the wage being `1`): the infimum of the costs `L + ∑ j ∈ S, P j * X j` of the input bundles
for `S` that produce one unit of output with the technology `F i S a`; by convention `0` when no
bundle produces one unit or the costs are unbounded below.

Source: [D. Acemoglu and P. D. Azar, *Endogenous Production Networks*
(§2.2, (3))][acemoglu2020endogenous]. -/
noncomputable def unitCost (E : Economy n ℓ) (i : Fin n) (S : Finset (Fin n)) (a : Fin ℓ → ℝ)
    (P : Fin n → ℝ) : ℝ :=
  sInf {c | ∃ L X, IsInputBundle S L X ∧ E.F i S a L X = 1 ∧ c = L + ∑ j ∈ S, P j * X j}

/-- An equilibrium `(P, S, C, L, X, Y)` of an economy with endogenous choice of suppliers, with
the wage as numeraire: positive prices `P`, supplier sets `S`, consumption `C`, labor `L`,
intermediate inputs `X` (`X i j` of good `j` used by industry `i`) and outputs `Y` such that

1. (contestability) the price of each industry is its distortion factor `1 + μ i` times its unit
   cost with its chosen suppliers and their productivity;
2. (consumer maximization) `C` maximizes utility over nonnegative consumption vectors subject to
   the budget `1 + ∑ i, Λ i`, where
   `Λ i = rebate i * (μ i / (1 + μ i)) * P i * Y i` is the rebated revenue from distortions;
3. (cost minimization) each `(L i, X i)` is an input bundle for `S i` of least cost among those
   producing `Y i`, and `S i` minimizes the unit cost over all supplier sets (Definition 1 says a
   solution to the one-unit problem (3); following the page, it is read here scaled to output
   `Y i`);
4. (market clearing) `C i + ∑ j, X j i = (1 - (1 - rebate i) * (μ i / (1 + μ i))) * Y i` for each
   good, `Y i = F i (S i) (A i (S i)) (L i) (X i)`, and labor sums to `1`.

The vector `S` of supplier sets is the equilibrium production network.

Source: [D. Acemoglu and P. D. Azar, *Endogenous Production Networks*
(§2.3, Definition 1)][acemoglu2020endogenous]. -/
structure IsEquilibrium (E : Economy n ℓ) (P : Fin n → ℝ) (S : Fin n → Finset (Fin n))
    (C L : Fin n → ℝ) (X : Fin n → Fin n → ℝ) (Y : Fin n → ℝ) : Prop where
  price_pos : ∀ i, 0 < P i
  contestability : ∀ i, P i = (1 + E.μ i) * E.unitCost i (S i) (E.A i (S i)) P
  consumer : MathlibExt.Economics.Consumer.IsMarshallianDemand E.u {C | ∀ i, 0 ≤ C i} P
    (1 + ∑ i, E.rebate i * (E.μ i / (1 + E.μ i)) * P i * Y i) C
  inputBundle : ∀ i, IsInputBundle (S i) (L i) (X i)
  costMin : ∀ i L' X', IsInputBundle (S i) L' X' → E.F i (S i) (E.A i (S i)) L' X' = Y i →
    L i + ∑ j ∈ S i, P j * X i j ≤ L' + ∑ j ∈ S i, P j * X' j
  supplierChoice : ∀ i T, E.unitCost i (S i) (E.A i (S i)) P ≤ E.unitCost i T (E.A i T) P
  goodsClearing : ∀ i, C i + ∑ j, X j i = (1 - (1 - E.rebate i) * (E.μ i / (1 + E.μ i))) * Y i
  output : ∀ i, Y i = E.F i (S i) (E.A i (S i)) (L i) (X i)
  laborClearing : ∑ j, L j = 1

end Economy

end Domains.Economics.EndogenousProductionNetworks
