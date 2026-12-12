/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Rousset's isolation-by-distance regression

Demes sit at the points of the lattice `ℤ` (a linear habitat) or `ℤ × ℤ` (a two-dimensional
habitat) at unit spacing, and each holds `N` diploid individuals, that is `2N` genes, so the
population density is `D = N`. Each generation, every gene descends from a parental gene whose
deme lies at an offset drawn from a backward dispersal distribution `m`, and mutates to a new
allele with probability `μ` (infinite alleles). `Q x` is the equilibrium probability that two
distinct genes in demes differing by `x` are identical by descent, and
`F_ST(x) = (Q 0 - Q x) / (1 - Q x)`. Rousset (1997) showed that, as `μ → 0⁺`,
`F_ST / (1 - F_ST)` grows like `r / (4 D σ²)` with the distance `r` on a line, and like
`log r / (4 π D σ²)` in two dimensions, where `σ²` is the axial variance of dispersal.

## Main definitions

* `pairKernel`: the one-generation transition of the displacement between two gene lineages.
* `IsDispersalKernel`: a symmetric dispersal distribution whose lineage displacements reach
  every deme.
* `IsEquilibriumIdentity`: Malécot's equilibrium recursion for identity by descent.
* `fstRatio`: Rousset's ratio `F_ST / (1 - F_ST)`.

## Main statements

* `fstRatio_isolation_by_distance`: the low-mutation limit of `F_ST / (1 - F_ST)` is
  asymptotic to `r / (4 D σ²)` in one dimension and to `log r / (4 π D σ²)` in two.

## References

* F. Rousset, *Genetic differentiation and estimation of gene flow from F-statistics under
  isolation by distance*, Genetics 145 (1997), 1219–1228,
  https://doi.org/10.1093/genetics/145.4.1219.
* F. Rousset, *Genetic Structure and Selection in Subdivided Populations*, Monographs in
  Population Biology 40, Princeton University Press, Princeton, 2004.
-/

@[expose] public section

open Filter Topology

namespace WantedExt.Biology.IsolationByDistanceRegressionWanted

variable {G : Type*} [AddCommGroup G]

/-- The one-generation transition of the displacement between two gene lineages: if the demes
of two genes differ by `x` (first minus second) and the parent of each gene lives at an
independent offset drawn from the dispersal distribution `m`, then the demes of the two
parents differ by `z` with probability `∑' y, m y * m (y + (z - x))`. -/
noncomputable def pairKernel (m : G → ℝ) (x z : G) : ℝ :=
  ∑' y, m y * m (y + (z - x))

/-- `m` is a backward dispersal distribution on the lattice `G`, where `m z` is the
probability that the parent of a gene lives at offset `z` from the deme of the gene: it is
nonnegative, has total mass one and is symmetric, and the differences `x - y` of offsets of
positive probability generate `G`, so the displacement between two lineages can reach every
point of the lattice. -/
def IsDispersalKernel (m : G → ℝ) : Prop :=
  (∀ z, 0 ≤ m z) ∧ HasSum m 1 ∧ (∀ z, m (-z) = m z) ∧
    AddSubgroup.closure {w | ∃ x y, 0 < m x ∧ 0 < m y ∧ w = x - y} = ⊤

/-- `Q` is the equilibrium probability of identity by descent under infinite-alleles mutation
with probability `μ` per gene per generation, dispersal distribution `m` and `N` diploid
individuals (`2N` genes) per deme: `Q x` is the probability that two distinct genes in demes
differing by `x` are identical by descent. It is bounded and satisfies Malécot's recursion:
neither gene mutates (probability `(1 - μ)²`), the demes of their parents differ by `z` with
probability `pairKernel m x z`, and two genes whose parents live in one deme descend from the
same parental gene with probability `1 / (2N)`, so that
`Q x = (1 - μ)² (∑' z, pairKernel m x z * Q z + pairKernel m x 0 * (1 - Q 0) / (2N))`. -/
def IsEquilibriumIdentity (m : G → ℝ) (N : ℕ) (μ : ℝ) (Q : G → ℝ) : Prop :=
  (∃ C, ∀ x, |Q x| ≤ C) ∧
    ∀ x, Q x = (1 - μ) ^ 2 *
      (∑' z, pairKernel m x z * Q z + pairKernel m x 0 * (1 - Q 0) / (2 * (N : ℝ)))

/-- Rousset's differentiation ratio `F / (1 - F)` between demes differing by `x`, where
`F = (Q 0 - Q x) / (1 - Q x)` is the pairwise `F_ST`. -/
noncomputable def fstRatio (Q : G → ℝ) (x : G) : ℝ :=
  let F := (Q 0 - Q x) / (1 - Q x)
  F / (1 - F)

/-- **Rousset's isolation-by-distance regression.** Let each deme of the lattice, at unit
spacing, hold `N` diploid individuals, so that the population density is `D = N`.

1. On the line `ℤ`, let `m` be a dispersal distribution (`IsDispersalKernel`) with axial
   variance `σ² = ∑ z, m z * z²`, and for every mutation probability `0 < μ < 1` let `Q μ` be
   an equilibrium identity function (`IsEquilibriumIdentity m N μ`). Then for every
   displacement `x` the ratio `F_ST / (1 - F_ST)` (`fstRatio (Q μ) x`) converges as `μ → 0⁺`,
   and its limit `L` satisfies `L r / r → 1 / (4 D σ²)` as the distance `r → ∞`.
2. On the plane `ℤ × ℤ`, let `m` be a dispersal distribution with axial variances
   `∑ z, m z * z₁² = ∑ z, m z * z₂² = σ²` and `∑ z, m z * z₁ * z₂ = 0`, and let `Q μ` be as
   above. Then for every displacement `x` the ratio converges as `μ → 0⁺`, and its limit `L`
   satisfies `L x / log ‖x‖ → 1 / (4 π D σ²)` as `x` leaves every finite set, where `‖x‖` is
   the Euclidean length of `x`.

The source assumes `N ≥ 1` (`_hN`); at `N = 0` Lean's convention `a / 0 = 0` makes the
recursion force `Q μ = 0`, so both sides of each limit are `0`.

Source: F. Rousset, *Genetic differentiation and estimation of gene flow from F-statistics
under isolation by distance*, Genetics 145 (1997), 1219–1228,
https://doi.org/10.1093/genetics/145.4.1219; F. Rousset, *Genetic Structure and Selection in
Subdivided Populations*, Princeton University Press, 2004. -/
theorem_wanted fstRatio_isolation_by_distance (N : ℕ) (_hN : 1 ≤ N) :
    (∀ (m : ℤ → ℝ) (σ2 : ℝ) (Q : ℝ → ℤ → ℝ), IsDispersalKernel m →
      HasSum (fun z => m z * (z : ℝ) ^ 2) σ2 →
      (∀ μ : ℝ, 0 < μ → μ < 1 → IsEquilibriumIdentity m N μ (Q μ)) →
      ∃ L : ℤ → ℝ, (∀ x, Tendsto (fun μ => fstRatio (Q μ) x) (𝓝[>] 0) (𝓝 (L x))) ∧
        Tendsto (fun r : ℕ => L (r : ℤ) / (r : ℝ)) atTop
          (𝓝 (1 / (4 * (N : ℝ) * σ2)))) ∧
    (∀ (m : ℤ × ℤ → ℝ) (σ2 : ℝ) (Q : ℝ → ℤ × ℤ → ℝ), IsDispersalKernel m →
      HasSum (fun z => m z * (z.1 : ℝ) ^ 2) σ2 →
      HasSum (fun z => m z * (z.2 : ℝ) ^ 2) σ2 →
      HasSum (fun z => m z * ((z.1 : ℝ) * (z.2 : ℝ))) 0 →
      (∀ μ : ℝ, 0 < μ → μ < 1 → IsEquilibriumIdentity m N μ (Q μ)) →
      ∃ L : ℤ × ℤ → ℝ, (∀ x, Tendsto (fun μ => fstRatio (Q μ) x) (𝓝[>] 0) (𝓝 (L x))) ∧
        Tendsto (fun x : ℤ × ℤ => L x / Real.log (Real.sqrt ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2)))
          cofinite (𝓝 (1 / (4 * Real.pi * (N : ℝ) * σ2))))

end WantedExt.Biology.IsolationByDistanceRegressionWanted
