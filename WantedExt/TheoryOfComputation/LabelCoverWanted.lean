/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.PCP.TwoProverGame
public import Mathlib.Data.Set.Card

@[expose] public section

namespace MathlibExt.TheoryOfComputation.LabelCoverWanted

open Cslib.Complexity.PCP (TwoProverGame)
open Cslib.Crypto.Framework (winProb)

structure LabelCoverObjects (U W E β γ : Type*) where
  referee : PMF E
  satisfied : (U → β) → (W → γ) → E → Prop
  score : (U → β) → (W → γ) → ℝ
  value : ℝ
  gapYes : ℝ → ℝ → Prop
  gapNo : ℝ → ℝ → Prop

noncomputable def edgeGame (U W E β γ : Type*)
    [Fintype U] [Fintype W] [Fintype β] [Fintype γ]
    (left : E → U) (right : E → W) (projection : E → β → γ) (e : E) :
    TwoProverGame U W β γ := by
  classical
  exact {
    questionLaw := PMF.pure (left e, right e)
    accept := fun _ _ a b => decide (projection e a = b)
  }

noncomputable def acceptance (U W E β γ : Type*)
    [Fintype U] [Fintype W] [Fintype β] [Fintype γ]
    (left : E → U) (right : E → W) (projection : E → β → γ)
    (referee : PMF E) (ℓ : U → β) (r : W → γ) : PMF Bool :=
  referee.bind fun e =>
    let H := edgeGame U W E β γ left right projection e
    H.questionLaw.map fun q => H.accept q.1 q.2 (ℓ q.1) (r q.2)

/-- **Label Cover (projection games).** Let $U$, $W$ and $E$ be finite vertex and edge sets,
with $E$ nonempty, and let $\beta$ and $\gamma$ be finite nonempty label sets. The endpoint maps
$left : E \to U$ and $right : E \to W$ specify a bipartite multigraph: different edges may have
identical endpoints and different projections $projection\ e : \beta \to \gamma$. For these
instance data, Label Cover consists of a uniform referee law on $E$, the satisfaction predicate
for local labellings $\ell : U \to \beta$ and $r : W \to \gamma$, their scores, the maximum
score, and the yes/no membership predicates of the gap promise problem. An edge is satisfied
exactly when $projection\ e\ (\ell\ (left\ e)) = r\ (right\ e)$; the score is the number of
satisfied edges divided by the number of edges, and the value is an attained maximum over the
pairs of local labellings. For $0 < s < c \le 1$, the gap promise accepts instances of value at
least $c$ and rejects instances of value at most $s$. The referee samples an edge and runs its
point-mass `TwoProverGame`, sending its left endpoint to the left prover and its right endpoint
to the right prover and checking the projection. One common pair of local answer functions is
used for all sampled edges. The score is the acceptance probability of this experiment,
equivalently the referee-weighted sum of the edge games' success probabilities; the maximum is
taken after averaging over edges. Parallel edges retain their own projection checks.
Nonemptiness ensures that the uniform law and the maximum are defined.

Sources: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*,
Cambridge University Press (2009); J. Håstad, "Some Optimal Inapproximability Results",
*Journal of the ACM* 48(4) (2001). -/
public def_wanted labelCover (U W E β γ : Type*)
    [Fintype U] [Fintype W] [Fintype E] [Fintype β] [Fintype γ]
    [Nonempty E] [Nonempty β] [Nonempty γ]
    (left : E → U) (right : E → W) (projection : E → β → γ) :
    { G : LabelCoverObjects U W E β γ //
      (∀ e : E, G.referee e = (Fintype.card E : ENNReal)⁻¹) ∧
      (∀ (ℓ : U → β) (r : W → γ) (e : E),
        G.satisfied ℓ r e ↔ projection e (ℓ (left e)) = r (right e)) ∧
      (∀ (ℓ : U → β) (r : W → γ),
        G.score ℓ r = ({e : E | G.satisfied ℓ r e}.ncard : ℝ) /
          (Fintype.card E : ℝ)) ∧
      (∀ (ℓ : U → β) (r : W → γ),
        G.score ℓ r = winProb (acceptance U W E β γ left right projection G.referee ℓ r) ∧
        G.score ℓ r = ∑ e : E, (G.referee e).toReal *
          (edgeGame U W E β γ left right projection e).successProb (ℓ, r)) ∧
      IsGreatest (Set.range fun σ : (U → β) × (W → γ) => G.score σ.1 σ.2) G.value ∧
      (∀ (c s : ℝ), 0 < s → s < c → c ≤ 1 →
        (G.gapYes c s ↔ c ≤ G.value) ∧ (G.gapNo c s ↔ G.value ≤ s)) }

end MathlibExt.TheoryOfComputation.LabelCoverWanted
