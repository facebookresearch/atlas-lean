/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Convex.FirstOrderCondition
public import MathlibExt.GameTheory.PotentialGame

@[expose] public section

open MathlibExt.GameTheory.PotentialGame

namespace MathlibExt.GameTheory.PotentialGameWanted

/-- **Coordinatewise maxima of a concave potential.** For finitely many players with
nonempty convex real strategy sets, an exact payoff potential that is concave on the
feasible product and extends to a continuously differentiable function on an open
neighborhood has precisely its global maximizers as pure Nash equilibria.
The cost-oriented game predicates are applied to negative payoffs and negative potential;
decidable equality of players is used to express unilateral updates.

Sources: D. Monderer and L. S. Shapley, *Potential Games*, Games and Economic Behavior 14
(1996), 124–143, §2, equation (2.2) with weights one and Lemma 2.1;
S. Boyd and L. Vandenberghe, *Convex Optimization* (2004), §4.2.3, equations (4.20)–(4.21);
P. Tseng, *Convergence of a Block Coordinate Descent Method for Nondifferentiable
Minimization*, Journal of Optimization Theory and Applications 109 (2001), 475–494,
§3, equations (4)–(5) and Lemma 3.1; M. Yildiz, *Potential Games*, MIT OpenCourseWare
14.126, Spring 2024, slide 14 (point masses) and slide 5, Proposition, part 2.
The convex optimality prerequisite is
`MathlibExt.Analysis.Convex.FirstOrderCondition.isMinOn_iff_forall_fderiv_nonneg`,
applied to the negative extension. -/
theorem_wanted isPureNash_iff_forall_potential_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Set ℝ)
    (hNonempty : ∀ i, (S i).Nonempty)
    (hConvex : ∀ i, Convex ℝ (S i))
    (u : ι → (∀ i, ↥(S i)) → ℝ)
    (Φ : (∀ i, ↥(S i)) → ℝ)
    (F : (ι → ℝ) → ℝ)
    (U : Set (ι → ℝ))
    (hOpen : IsOpen U)
    (hSubset : Set.pi Set.univ S ⊆ U)
    (hC1 : ContDiffOn ℝ 1 F U)
    (hRestrict : ∀ x : ∀ i, ↥(S i), F (fun i => (x i : ℝ)) = Φ x)
    (hConcave : ConcaveOn ℝ (Set.pi Set.univ S) F)
    (hExact : IsExactPotential (fun i x => -u i x) (fun x => -Φ x))
    (x : ∀ i, ↥(S i)) :
    IsPureNash (fun i y => -u i y) x ↔ ∀ y : ∀ i, ↥(S i), Φ y ≤ Φ x

end MathlibExt.GameTheory.PotentialGameWanted
