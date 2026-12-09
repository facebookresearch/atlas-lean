/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.MDP.WitnessRankKernel

/-!
# Witness rank

The characterization of the witness rank of a finite class of measurable-kernel models of a
contextual decision process (`CSLibExt.Algorithms.Lean.MDP.WitnessRankKernel`) by bounded
factorizations, and the attainment of the rank and of its supremum over stages.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.WitnessRank

open MeasureTheory ProbabilityTheory
open scoped Matrix

/-- **Bounded-factorization characterization of the measurable-kernel witness rank.** For a finite
model class on a general measurable context space, the stagewise rank is the least nonnegative
`β`-bounded-factorization dimension of a matrix between scaled average Bellman errors and witnessed
model misfits. Dimension zero is allowed, and the rank is infinite exactly when no admissible
bounded factorization exists. These characterizations hold for an arbitrary test class, assuming a
horizon $H > 0$, a scale $0 < \kappa \le 1$ and a bound $\beta > 0$; the horizon supremum is
attained at some stage. Bellman domination is needed only for the conditional claim that the
real-projected misfit matrix is admissible and that some admissible matrix attains the minimum,
including an infinite minimum.

Models share the measurable context space, the finite nonempty action space (with measurable
singletons) and the level map; their initial distributions may differ. Reward and transition kernels
are measurable probability kernels. The true model and every model in the class are measurable
contextual decision processes: levels are measurable, initial mass sits on level zero, transitions
from levels below the horizon `H` land on the next level, rewards lie in $[0, 1]$ almost surely, and
total reward is at most one almost surely under every measurable deterministic policy. Selected
policies are measurable and optimal at every context
in their own models. Optimal values are computed by finite-horizon dynamic programming,
independently of initial laws. Misfit chooses one test before averaging, uses true visitation,
and draws rewards and next contexts independently. Extended-real misfits retain an unbounded
supremum for arbitrary test classes (the empty class gives $\bot$, so not an integral probability
metric in general). Lean stage `h` is source stage $h + 1$, and terminal action values vanish
at level `H`.

This states the source's Definition 5 in extended-natural form: the rank is the $\mathbb{N}_\infty$
infimum of `Matrix.boundedFactorizationRank` over the admissible matrices, and the attainment claim
says the infimum is a minimum.

Source: W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford,
*Model-based RL in Contextual Decision Processes: PAC bounds and Exponential Improvements
 over Model-free Approaches*, COLT 2019, PMLR 99:2898–2933;
https://arxiv.org/abs/1811.08540v3, Sections 2.1–2.2, Definition 3, Eqs. (2)–(4),
Assumption 2 and Definition 5. -/
theorem_wanted witnessRank_characterization {X A : Type*} [MeasurableSpace X]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {H : ℕ} (hH : 0 < H) (level : X → Fin (H + 1))
    (Mstar : Model X A) (pol : Model X A → X → A)
    (𝓜 : Finset (Model X A)) (𝓕 : Set (X × A × ℝ × X → ℝ)) (κ β : ℝ)
    (hcdpStar : IsContextualDecisionProcess level Mstar)
    (hcdp : ∀ M ∈ 𝓜, IsContextualDecisionProcess level M)
    (hpol : ∀ M ∈ 𝓜, IsOptimalPolicy level M (pol M))
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hβ : 0 < β) :
    (∀ h : Fin H,
      (∀ k : ℕ, witnessRank level Mstar pol 𝓜 𝓕 κ β h ≤ (k : ℕ∞) ↔
        ∃ U V : Matrix 𝓜 (Fin k) ℝ,
          U * Vᵀ ∈ witnessMatrices level Mstar pol 𝓜 𝓕 κ h ∧
            ∀ M M' : 𝓜, ‖WithLp.toLp 2 (U M)‖ * ‖WithLp.toLp 2 (V M')‖ ≤ β) ∧
      (witnessRank level Mstar pol 𝓜 𝓕 κ β h = ⊤ ↔
        ¬ ∃ (k : ℕ) (U V : Matrix 𝓜 (Fin k) ℝ),
          U * Vᵀ ∈ witnessMatrices level Mstar pol 𝓜 𝓕 κ h ∧
            ∀ M M' : 𝓜, ‖WithLp.toLp 2 (U M)‖ * ‖WithLp.toLp 2 (V M')‖ ≤ β) ∧
      (IsBellmanDominated level Mstar pol 𝓜 𝓕 →
        (fun M M' : 𝓜 => (witnessedMisfit Mstar (pol M) (pol M') M' h 𝓕).toReal) ∈
          witnessMatrices level Mstar pol 𝓜 𝓕 κ h ∧
        ∃ B ∈ witnessMatrices level Mstar pol 𝓜 𝓕 κ h,
          B.boundedFactorizationRank β = witnessRank level Mstar pol 𝓜 𝓕 κ β h)) ∧
    maxWitnessRank level Mstar pol 𝓜 𝓕 κ β =
      ⨆ h : Fin H, witnessRank level Mstar pol 𝓜 𝓕 κ β h ∧
    ∃ h : Fin H,
      maxWitnessRank level Mstar pol 𝓜 𝓕 κ β = witnessRank level Mstar pol 𝓜 𝓕 κ β h

end Cslib.Algorithms.Lean.MarkovDecision.WitnessRank

end
