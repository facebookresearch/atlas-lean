/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.BoundedTreeDegreeLaw
public import MathlibExt.Probability.LargeDeviationPrinciple
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Limit laws for the degree profile of a bounded labeled tree

Fix `D ≥ 2` and the real degree costs as the number of labels `N ≥ 2` tends to infinity.
The labeled-tree law is the one in Y. Bakhtin and C. Heitsch, *Large Deviations for
Random Trees*, Journal of Statistical Physics 132 (2008), 551–560,
doi:10.1007/s10955-008-9540-0. The finite comparison here uses the explicit corrected
radius for `N ≥ 2`: `4/N` at cap two and `2/N` at higher caps. Either tends uniformly to zero.
For a sequence indexed by all naturals we use two labels in its first two terms;
from index two onward the number of labels is exactly the speed index.
-/

@[expose] public section
open Filter MeasureTheory Topology
open scoped ENNReal
open MathlibExt.Probability.LargeDeviationPrinciple

namespace MathlibExt.Probability.BoundedTreeDegree

/-- On the mean-two simplex the degree functional is strictly convex and has a unique minimizer,
including when the simplex reduces to the single degree-two profile. -/
theorem_wanted unique_degree_minimizer {D : ℕ} (hD : 2 ≤ D) (β : ℝ) (hβ : 0 < β)
    (c : Fin D → ℝ) : StrictConvexOn ℝ (meanTwo D) (functional β c) ∧
      ∃! p : meanTwo D, ∀ q : meanTwo D, functional β c p.val ≤ functional β c q.val

/-- For fixed `D ≥ 2`, as `N ≥ 2` tends to infinity, the second marginals of the deterministic
tree couplings satisfy the speed-`N` LDP on mean-two profiles, with the entropy, degree energy
and log-factorial functional centered at its minimum. No large-deviation or counting asymptotic
is assumed of the input laws. -/
theorem_wanted corrected_degree_ldp {D : ℕ} (hD : 2 ≤ D) (β : ℝ) (hβ : 0 < β)
    (c : Fin D → ℝ) : SatisfiesLDP
      (fun n => ((jointLaw (le_max_right n 2) hD β c).map Prod.snd).toMeasure) (rate β c)

/-- For fixed `D ≥ 2` and every positive radius, as `N ≥ 2` tends to infinity the probability
that the *original* observed profile is at least that far in ℓ¹ from the minimizing profile
tends to zero and is eventually bounded by `exp (-a N)` for some positive `a` depending on
the radius and model. -/
theorem_wanted empirical_degree_concentration {D : ℕ} (hD : 2 ≤ D) (β : ℝ) (hβ : 0 < β)
    (c : Fin D → ℝ) (p : meanTwo D)
    (hp : ∀ q : meanTwo D, functional β c p.val ≤ functional β c q.val) (ε : ℝ) (hε : 0 < ε) :
    let tail := fun n : ℕ => (empiricalLaw (le_max_right n 2) hD β c).toMeasure
      {x : Cube D | ε ≤ l1 x.val p.val}
    Tendsto tail atTop (𝓝 0) ∧ ∃ a : ℝ, 0 < a ∧
      ∀ᶠ n in atTop, tail n ≤ ENNReal.ofReal (Real.exp (-a * n))

end MathlibExt.Probability.BoundedTreeDegree
