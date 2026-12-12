/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.LevelTwoNetworkClasses
public import Domains.Biology.Phylogenetics.LevelTwoNetworkSingularity
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-! # Square-root transfer for labelled level-two network counts -/

@[expose] public section

namespace Phylogenetics.LevelTwo

/-- For every leaf size `n` and each of the eight choices of structural class and planarity
regime, the number of root- and leaf-label-preserving graph isomorphism classes equals
`n!` times the degree-`n` coefficient of the corresponding decorated-root EGF over `ℚ`.
The unrestricted regime includes all level-two networks of the chosen structural class;
the outer-planar regime is equivalently terminal planar. Size zero contributes zero.
Sources: Liu, Lu, Wu and Yu, arXiv:2601.21578v1, §3, Eq. (2) and Lemma 3.1 (unrestricted
tree-child); Bouvel, Gambette and Mansouri, arXiv:1909.10460v3, §7.1, Theorem 7.1
(unrestricted general). The six other kernels specialize the decorated generators of Fig. 4;
the all-class identification with graph cardinalities is the target here. -/
public theorem_wanted graphCount_eq_factorial_mul_coeff_egf (outer : Bool) (f : Family) (n : ℕ) :
    (graphCount outer f n : ℚ) = (n.factorial : ℚ) * PowerSeries.coeff n (egf outer f)

/-- For each structural class (general, tree-child, galled or both) and either planarity
regime (unrestricted, equivalently upward planar; or outer, equivalently terminal planar),
let `w` be its positive critical side weight, `ρ` the critical value of the inverse curve,
`γ=1/(eρ)` and `c=√(ρ/((1+w)L'(w)))`, where `L` is the class's characteristic load.
The number of leaf-label-preserving isomorphism classes on `n` leaves is asymptotic to
`c n^(n-1) γ^n` as `n → ∞`. The amplitude is expressed in the side coordinate:
`t=w/(1+w)` and `x''(w)=-L'(w)/(1+w)³` at the critical point.
Sources: Liu, Lu, Wu and Yu, *Asymptotic Enumeration of Subclasses of Level-2 Phylogenetic
Networks*, arXiv:2601.21578v1, Proposition 1.1, Theorems 2.1 and 3.2, §3; positive-coordinate
formula for the prefactor derived from their singular-inversion formula. -/
public theorem_wanted graphCount_asymptotic (outer : Bool) (f : Family) :
    let w := criticalSide outer f
    let ρ := sideCurve outer f w
    let γ := 1 / (Real.exp 1 * ρ)
    let c := Real.sqrt (ρ / ((1 + w) * deriv (criticalLoad outer f) w))
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (graphCount outer f n : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ (n - 1) * γ ^ n)

end Phylogenetics.LevelTwo
