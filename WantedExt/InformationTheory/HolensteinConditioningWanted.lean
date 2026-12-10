/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.TotalVariationDistance
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace InformationTheory

open MathlibExt.Probability.TotalVariationDistance (totalVariationDist)
open MeasureTheory
open scoped ENNReal

-- The event indicator is part of the joint law. In particular, the event need not be
-- determined by the observations; dropping the indicator recovers their original law.
/-- **Holenstein's conditioning lemma.** Given $T=t$, let $U_1,\ldots,U_k$ be independent,
with arbitrary side information $V$. Condition on an event $W$ of positive probability $w$.
Sum over $j$ the statistical distance between the conditional triple $(T,U_j,V)$ and the law
obtained by drawing $(T,V)$ conditionally and sampling $U_j$ afresh given $T$. This is at most
$\sqrt{k}\sqrt{\log_2|V^*|+\log_2(1/w)}$, where $V^*$ is the conditional support.
For a product marginal without side information, $w$ is at most $2^{-\sum_j\delta_j^2}$,
where $\delta_j$ compares the conditional and original $j$th marginal.

Source: T. Holenstein, [*Parallel Repetition: Simplifications and the No-Signaling
Case*](https://theoryofcomputing.org/articles/v005a008/),
Theory of Computing 5 (2009), equation (2.2), Lemmas 4.1–4.2 and Corollary 4.3. -/
public theorem_wanted holenstein_conditioning_with_side_information {T U V : Type*}
    [Fintype T] [Fintype U] [Fintype V] [MeasurableSpace T] [MeasurableSingletonClass T]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    (k : ℕ) :
    (∀ (p : PMF T) (K : T → Fin k → PMF U) (L : T → (Fin k → U) → PMF V)
      (P : PMF ((T × (Fin k → U) × V) × Bool)),
      (∀ t u v, P.map Prod.fst (t, u, v) = p t * (∏ i, K t i (u i)) * L t u v) →
      let W := {a : (T × (Fin k → U) × V) × Bool | a.2 = true}
      ∀ hW : ∃ a ∈ W, a ∈ P.support,
      let Q := (P.filter W hW).map Prod.fst
      let w := ((P.map Prod.snd) true).toReal
      let Vstar := ((Q.map fun a => a.2.2).support).ncard
      let TV := Q.map fun a => (a.1, a.2.2)
      let δ := fun j : Fin k => totalVariationDist
        (Q.map fun a => (a.1, a.2.1 j, a.2.2)).toMeasure
        (TV.bind fun tv => (K tv.1 j).map fun u => (tv.1, u, tv.2)).toMeasure
      (∑ j, δ j) ≤ Real.sqrt k * Real.sqrt (Real.logb 2 Vstar + Real.logb 2 (1 / w))) ∧
    (∀ (p : Fin k → PMF U) (P : PMF ((Fin k → U) × Bool)),
      (∀ u, P.map Prod.fst u = ∏ j, p j (u j)) →
      let W := {a : (Fin k → U) × Bool | a.2 = true}
      ∀ hW : ∃ a ∈ W, a ∈ P.support,
      let Q := (P.filter W hW).map Prod.fst
      let w := ((P.map Prod.snd) true).toReal
      let S := ∑ j, (totalVariationDist (Q.map fun u => u j).toMeasure (p j).toMeasure) ^ 2
      w ≤ (2 : ℝ) ^ (-S))

end InformationTheory
