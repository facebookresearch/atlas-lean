/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Finset.Max

/-! # Closest network proximity and its degree-matched z-score -/

@[expose] public section

open scoped BigOperators

namespace WantedExt.Biology.ClosestNetworkProximityWanted

/-- **Closest network proximity and its degree-matched z-score.**

On a finite connected undirected graph, proximity between nonempty disease and
target sets averages shortest-path distances to the nearest vertex of the opposite set in
both directions. It is symmetric, vanishes exactly when the sets coincide, and is bounded by
the graph diameter.

For a positive number of degree-matched reference pairs, the empirical mean and population
standard deviation determine a z-score precisely when the standard deviation is positive.
Constant reference proximities, including degree-matched draws of two full vertex sets,
give zero standard deviation and no z-score. Proximality requires both a z-score below
`-3 / 2` and an empirical lower-tail fraction below `1 / 20`; the source uses `B = 1000`.

Finiteness and nonemptiness make the minima and averages meaningful. Degree matching here
means exact equality of degree multisets, a specialization of similar degree distributions.
Reference pairs are supplied as a realized sample, without a sampling law. Standard deviation
uses divisor `B`; the empirical p-value counts ties with `≤` and uses the uncorrected fraction
`k / B`. No permutation-test calibration guarantee is asserted. Values on empty sets are
unconstrained.

Source: Y. Zhou, Y. Hou, J. Shen, Y. Huang, W. Martin and F. Cheng,
"Network-based drug repurposing for novel coronavirus 2019-nCoV/SARS-CoV-2",
Cell Discovery 6 (2020), 14, Methods, "Network proximity measure", Eqs. (1)–(2),
https://doi.org/10.1038/s41421-020-0153-3.

Source: E. Guney, J. Menche, M. Vidal and A.-L. Barabási,
"Network-based in silico drug efficacy screening", Nature Communications 7 (2016), 10331,
https://doi.org/10.1038/ncomms10331 (related directional closest measure). -/
public def_wanted closestNetworkProximity
    (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) :
    { proximity : Finset V → Finset V → ℝ //
      ∀ (C T : Finset V) (hC : C.Nonempty) (hT : T.Nonempty),
        proximity C T =
          ((∑ c ∈ C, ((T.image (G.dist c)).min' (hT.image (G.dist c)) : ℝ)) +
            ∑ t ∈ T, ((C.image (G.dist t)).min' (hC.image (G.dist t)) : ℝ)) /
              ((C.card : ℝ) + (T.card : ℝ)) ∧
        proximity C T = proximity T C ∧
        (proximity C T = 0 ↔ C = T) ∧
        proximity C T ≤ (G.diam : ℝ) ∧
        ∀ (B : ℕ) (hB : 0 < B) (draws : Fin B → Finset V × Finset V),
          (∀ b, C.val.map (fun v => G.degree v) =
              (draws b).1.val.map (fun v => G.degree v) ∧
            T.val.map (fun v => G.degree v) = (draws b).2.val.map (fun v => G.degree v)) →
          let d := fun b : Fin B => proximity (draws b).1 (draws b).2
          let μ := Finset.univ.expect d
          let σ := Real.sqrt (Finset.univ.expect fun b => (d b - μ) ^ 2)
          let Z : Option ℝ := if 0 < σ then some ((proximity C T - μ) / σ) else none
          let pValue := ((Finset.univ.filter fun b => d b ≤ proximity C T).card : ℝ) / B
          let proximal : Prop := ∃ z : ℝ, Z = some z ∧ z < -(3 / 2 : ℝ) ∧ pValue < 1 / 20
          μ = (∑ b : Fin B, d b) / (B : ℝ) ∧
          σ = Real.sqrt ((∑ b : Fin B, (d b - μ) ^ 2) / (B : ℝ)) ∧
          (∀ z : ℝ, Z = some z ↔ 0 < σ ∧ z = (proximity C T - μ) / σ) ∧
          (Z.isSome ↔ 0 < σ) ∧
          (Z = none ↔ σ = 0) ∧
          ((∀ b₁ b₂ : Fin B, d b₁ = d b₂) → σ = 0 ∧ Z = none) ∧
          ((C = Finset.univ ∧ T = Finset.univ) → μ = 0 ∧ σ = 0 ∧ Z = none) ∧
          (proximal ↔ 0 < σ ∧ (proximity C T - μ) / σ < -(3 / 2 : ℝ) ∧
            pValue < (1 / 20 : ℝ)) }

end WantedExt.Biology.ClosestNetworkProximityWanted
