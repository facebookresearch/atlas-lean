/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.KRFDistanceCayleyCLT
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.UniformOn

/-!
# Limiting laws of local splits on independently sampled labelled trees

All statistics below are functions on the same ordered pair of trees at a given size. In
particular the comparison of the two radii uses the same draw, not two independent draws.
-/

@[expose] public section

namespace Phylogenetics.Cayley

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Asymptotics

local instance pairMeasurable (n : ℕ) : MeasurableSpace (Tree n × Tree n) := ⊤

local instance nonemptyTree (m : ℕ) : Nonempty (Tree (m + 3)) :=
  ⟨⟨_, SimpleGraph.isTree_pathGraph_add_one (m + 2)⟩⟩

local notation "P[" n "]" => uniformOn (Set.univ : Set (Tree n × Tree n))

private noncomputable abbrev scale (n : ℕ) : ℝ :=
  Real.sqrt ((Real.exp (-2) - 3 * Real.exp (-4)) * n)

/-- For two independent uniform labelled trees on `n ≥ 3` vertices and any natural `k`, the
`k`th falling factorial moment of their number of shared ordinary splits with a singleton side
is `k! * choose(n,k) * (1 - k/n)^(2n-4)`. For `k > n` both sides vanish. Starting at three
vertices excludes the two-vertex tree, in which the two leaves give only one unordered split.

Sources: M. Fuchs and M. Steel, Proposition 1(i), https://doi.org/10.1089/cmb.2025.0093. -/
theorem_wanted sharedLeafSplits_factorialMoment (n k : ℕ) (hn : 3 ≤ n) :
    (∫ p, (((sharedSingletonSplits p.1 p.2 (n - 2)).descFactorial k : ℕ) : ℝ) ∂P[n]) =
      (k.factorial : ℝ) * n.choose k * (1 - (k : ℝ) / n) ^ (2 * n - 4)

/-- For two independent uniform labelled trees on `n` vertices, let `X` count either all
shared ordinary splits or just those having a singleton side. As `n` tends to infinity,
`E[X] ~ n exp(-2)` and `Var[X] ~ n (exp(-2) - 3 exp(-4))`, for each count separately.

Sources: M. Fuchs and M. Steel, Proposition 1(ii), https://doi.org/10.1089/cmb.2025.0093. -/
theorem_wanted sharedSplits_moments (leavesOnly : Bool) :
    let X := fun (n : ℕ) (p : Tree n × Tree n) =>
      ((if leavesOnly then sharedSingletonSplits p.1 p.2 (n - 2)
        else sharedSplits p.1 p.2 (n - 2)) : ℝ)
    ((fun n => ∫ p, X n p ∂P[n]) ~[atTop] (fun n : ℕ => (n : ℝ) * Real.exp (-2))) ∧
      ((fun n => variance (X n) P[n]) ~[atTop]
        (fun n : ℕ => (n : ℝ) * (Real.exp (-2) - 3 * Real.exp (-4))))

/-- For one pair of independent uniform labelled trees on `n` vertices, let `S` and `U` count
shared local splits at radii `n - 2` and `n - 3`, respectively. The expected absolute
difference `E[|S - U|]` tends to zero. The subtraction here is signed before taking its norm.

Sources: M. Fuchs and M. Steel, arXiv:2412.20012v1, Lemma 12,
https://doi.org/10.1089/cmb.2025.0093. -/
theorem_wanted sharedSplits_sub_three_comparison :
    Tendsto (fun n : ℕ => ∫ p, |(sharedSplits p.1 p.2 (n - 2) : ℝ) -
      sharedSplits p.1 p.2 (n - 3)| ∂P[n]) atTop (𝓝 0)

/-- For `r = 2` or `r = 3`, draw two independent uniform labelled trees on `n = m + 3`
vertices. As `m → ∞`, the number of their shared `(n-r)`-local splits, centered at `n exp(-2)`
and divided by `sqrt(n (exp(-2) - 3 exp(-4)))`, tends in law to the standard normal.

Sources: M. Fuchs and M. Steel, arXiv:2412.20012v1, Theorems 2 and 13,
https://doi.org/10.1089/cmb.2025.0093. -/
theorem_wanted sharedSplits_normalLimit (r : ℕ) (hr : r = 2 ∨ r = 3) :
    TendstoInDistribution (fun (m : ℕ) (p : Tree (m + 3) × Tree (m + 3)) =>
      ((sharedSplits p.1 p.2 (m + 3 - r) : ℝ) - (m + 3 : ℝ) * Real.exp (-2)) / scale (m + 3))
      atTop id (fun m => P[m + 3]) (gaussianReal 0 1)

/-- For `r = 2` or `r = 3`, draw two independent uniform labelled trees on `n = m + 3`
vertices. As `m → ∞`, their `(n-r)`-RF distance, centered at `2n (1 - exp(-2))` and divided
by `2 sqrt(n (exp(-2) - 3 exp(-4)))`, tends in law to the standard normal.

Sources: M. Fuchs and M. Steel, arXiv:2412.20012v1, Corollary 4 and Theorem 13,
https://doi.org/10.1089/cmb.2025.0093. -/
theorem_wanted rfDistance_normalLimit (r : ℕ) (hr : r = 2 ∨ r = 3) :
    TendstoInDistribution (fun (m : ℕ) (p : Tree (m + 3) × Tree (m + 3)) =>
      ((rfDistance p.1 p.2 (m + 3 - r) : ℝ) - 2 * (m + 3 : ℝ) * (1 - Real.exp (-2))) /
        (2 * scale (m + 3))) atTop id (fun m => P[m + 3]) (gaussianReal 0 1)

end Phylogenetics.Cayley
