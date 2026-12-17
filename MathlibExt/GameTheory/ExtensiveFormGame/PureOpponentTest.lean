/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ExtensiveFormGame.Kuhn
import MathlibExt.GameTheory.BestReplyAlternative

/-!
# Testing terminal laws against pure opponents

**A test for two given mixtures.** Fix a player $i$ in a finite tree and two distributions
on that player's complete plans. Testing their terminal-history laws with deterministic
opponents gives precisely the same criterion as testing with independently randomized
opponents. Recall and payoffs play no role, and neither candidate strategy is constructed
from the other.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §6.2, Definition 6.2.6 and Remark 6.2.7, p. 121.
The source uses node reach probabilities; the finite terminal-history formulation is proved here.
-/

public section

namespace MathlibExt.GameTheory.ExtensiveFormGame

open Finset
open scoped ENNReal

variable {ι : Type*} {I : ι → Type*} {A : ∀ i, I i → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (I i)] [∀ i h, Fintype (A i h)]

-- Condition first on the opponents' complete plans. The mixing weights in the outer sum
-- do not depend on the focal distribution.
open Classical in
private theorem sum_over_opponents (t : ExtensiveFormGame ι I A) (i : ι)
    (σ : ∀ j, MixedStrategy A j) (μ : MixedStrategy A i) (l : t.Leaf) :
    t.mixedDistribution (Function.update σ i μ) l =
      ∑ v : StrategicGame.OpponentProfile (PureStrategy A) i, (∏ j, σ j.val (v j)) *
        (μ.bind fun a =>
          t.pureDistribution ((Equiv.piSplitAt i (PureStrategy A)).symm (a, v))) l := by
  classical
  let e := Equiv.piSplitAt i (PureStrategy A)
  have joint (a : PureStrategy A i) (v : StrategicGame.OpponentProfile (PureStrategy A) i) :
      mixedProfileDistribution (Function.update σ i μ) (e.symm (a, v)) =
        μ a * ∏ j, σ j.val (v j) := by
    change (∏ j, (Function.update σ i μ j) (e.symm (a, v) j)) = _
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, Function.update_self]
    simp only [e, Equiv.piSplitAt_symm_apply]
    congr 1
    exact prod_congr rfl fun j _ => by simp [j.2]
  rw [mixedDistribution, PMF.bind_apply, tsum_fintype, ← e.symm.sum_comp, Fintype.sum_prod_type,
    sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [PMF.bind_apply, tsum_fintype, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [joint]
  ac_rfl

/-- **Pure-opponent test for terminal histories.** In a game with finitely many players,
information sets and actions, fix two mixed strategies $\mu,\nu$ of player $i$. They yield
identical laws on terminal histories for every pure choice of opposing plans if and only if
they do so for every independent mixed profile of the opponents. The entry at $i$ in either
opponent test profile is overwritten. No player is required to have perfect recall.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §6.2, Definition 6.2.6 and Remark 6.2.7, p. 121, for the
pure-opponent criterion in terms of nodes; the terminal-law version for two mixtures is
proved here. -/
theorem pure_opponent_test_iff (t : ExtensiveFormGame ι I A) (i : ι) (μ ν : MixedStrategy A i) :
    (∀ π : ∀ j, PureStrategy A j,
      t.mixedDistribution (Function.update (fun j => PMF.pure (π j)) i μ) =
        t.mixedDistribution (Function.update (fun j => PMF.pure (π j)) i ν)) ↔
      ∀ σ : ∀ j, MixedStrategy A j,
        t.mixedDistribution (Function.update σ i μ) =
          t.mixedDistribution (Function.update σ i ν) := by
  classical
  constructor
  · intro hp σ
    ext l
    rw [sum_over_opponents, sum_over_opponents]
    refine sum_congr rfl fun v _ => congrArg (_ * ·) ?_
    obtain ⟨a, -⟩ := μ.support_nonempty
    let e := Equiv.piSplitAt i (PureStrategy A)
    have h := hp (e.symm (a, v))
    rw [mixedDistribution_update_pure, mixedDistribution_update_pure] at h
    simp only [StrategicGame.update_eq_piSplitAt_symm, e, Equiv.apply_symm_apply] at h
    exact congrArg (fun law : PMF t.Leaf => law l) h
  · intro hm π
    exact hm fun j => PMF.pure (π j)

end MathlibExt.GameTheory.ExtensiveFormGame
