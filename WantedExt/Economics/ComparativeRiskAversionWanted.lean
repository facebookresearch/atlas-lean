/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.ExpectedUtility.VonNeumannMorgenstern
public import Domains.Economics.Risk.ArrowPratt
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Order.Monotone.Basic

@[expose] public section

namespace WantedExt.Economics.ComparativeRiskAversionWanted

open Convexity MathlibExt.Economics.ExpectedUtility MathlibExt.Economics.Risk

def IsGamble {X : Type*} [Fintype X] (p : StdSimplex ℝ X) (g : X → ℝ) : Prop :=
  (∀ x, 0 < p.weights x) ∧ (∃ x, g x < 0) ∧ 0 < expectedUtility g p

def AcceptsGamble {X : Type*} [Fintype X] (u : ℝ → ℝ) (p : StdSimplex ℝ X) (g : X → ℝ)
    (w : ℝ) : Prop :=
  u w < expectedUtility (fun x => u (w + g x)) p

def NoLessRiskAverse (u_i u_j : ℝ → ℝ) : Prop :=
  ∀ (w : ℝ) ⦃X : Type⦄ [Fintype X] (p : StdSimplex ℝ X) (g : X → ℝ),
    IsGamble p g → AcceptsGamble u_i p g w → AcceptsGamble u_j p g w

def UniformlyNoLessRiskAverse (u_i u_j : ℝ → ℝ) : Prop :=
  ∀ ⦃X : Type⦄ [Fintype X] (p : StdSimplex ℝ X) (g : X → ℝ) (w_i : ℝ),
    IsGamble p g → AcceptsGamble u_i p g w_i → ∀ w_j : ℝ, AcceptsGamble u_j p g w_j

/-- **Comparative risk aversion through Arrow–Pratt coefficients.** For strictly increasing,
strictly concave and twice continuously differentiable utilities `u_i` and `u_j`, agent `i` is
no less risk averse than `j` (at every wealth, `j` accepts every gamble `i` accepts) if and
only if `ρ_i(w) ≥ ρ_j(w)` for every wealth `w`, and `i` is uniformly no less risk averse than
`j` (whenever `i` accepts a gamble at some wealth, `j` accepts it at every wealth) if and only
if `ρ_i(w_i) ≥ ρ_j(w_j)` for all wealth levels `w_i` and `w_j`, where `ρ` is the Arrow–Pratt
coefficient of absolute risk aversion.

Source: R. J. Aumann and R. Serrano, "An economic index of riskiness", _Journal of Political
Economy_ 116(5) (2008), 810–836, `https://doi.org/10.1086/591947`, Section IV.A, statements
(4.1.1) and (4.1.2). -/
theorem_wanted comparativeRiskAversion_arrowPratt {u_i u_j : ℝ → ℝ}
    (hi_mono : StrictMono u_i) (hj_mono : StrictMono u_j)
    (hi_conc : StrictConcaveOn ℝ Set.univ u_i)
    (hj_conc : StrictConcaveOn ℝ Set.univ u_j)
    (hi_smooth : ContDiff ℝ 2 u_i) (hj_smooth : ContDiff ℝ 2 u_j) :
    (NoLessRiskAverse u_i u_j ↔
      ∀ w, absoluteRiskAversion u_i w ≥ absoluteRiskAversion u_j w) ∧
    (UniformlyNoLessRiskAverse u_i u_j ↔
      ∀ w_i w_j, absoluteRiskAversion u_i w_i ≥ absoluteRiskAversion u_j w_j)

end WantedExt.Economics.ComparativeRiskAversionWanted
