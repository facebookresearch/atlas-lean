/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Problem record from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record `OWR-15578-008`),
CC BY 4.0.
# The Cartan–Hadamard conjecture: the Euclidean isoperimetric inequality (inequality only)

F. Schulze, Oberwolfach Report 35/2017 (Partial Differential Equations), pp. 2195-2196: the
classical Euclidean isoperimetric inequality (1) holds for bounded open sets of `ℝⁿ⁺¹` with
sufficiently regular boundary, with equality exactly for balls; the conjecture of Aubin,
Burago–Zalgaller and Gromov–Lafontaine–Pansu says that in every Cartan–Hadamard manifold
`(Mⁿ⁺¹, g)` (smooth, complete, simply connected, non-positive sectional curvature) "(1) holds".
Only the inequality is formalized: the equality case (equality only for domains isometric to a
Euclidean ball) is not part of the target. The sharp constant is taken from
F. Schulze, Geom. Funct. Anal. 30 (2020), §1:
`|Ω| ≤ (n + 1)^(-(n+1)/n) ω_{n+1}^(-1/n) |∂Ω|^((n+1)/n)`; the text of the report's display (1)
shows base `n` instead and could not be checked from the PDF.
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Topology.EMetricSpace.Diam
public import MathlibExt.Geometry.Manifold.Riemannian.Curvature
public import MathlibExt.Geometry.Manifold.Riemannian.Volume
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Geometry.CartanHadamardConjectureWanted

open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal

/-- The Cartan–Hadamard conjecture: let `(M, g)` be a Cartan–Hadamard manifold of dimension
`n + 1 ≥ 2` (boundaryless, model `𝓡 (n + 1)`, `C^∞` metric whose distance is the Riemannian
distance, complete, simply connected, sectional curvature `≤ 0`). Every bounded open set
`Ω = {ρ < 0}` with smooth boundary, given by a `C^∞` function `ρ : M → ℝ` with `dρ ≠ 0` on
`{ρ = 0}`, satisfies the Euclidean isoperimetric inequality
`(n + 1)^(n+1) ω_{n+1} |Ω|ⁿ ≤ |∂Ω|^(n+1)`, the `n`-th power of the sharp Euclidean inequality
`|Ω| ≤ (n + 1)^(-(n+1)/n) ω_{n+1}^(-1/n) |∂Ω|^((n+1)/n)`. Here `|Ω|` is the Riemannian volume,
`|∂Ω|` the normalized `n`-dimensional Hausdorff measure of the frontier and `ω_{n+1}` the volume
of the unit ball of `ℝⁿ⁺¹`. This is the inequality only; no equality or rigidity clause. -/
def conjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∀ (M : Type) [EMetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
      [IsManifold (𝓡 (n + 1)) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 (n + 1)) x)]
      [IsContMDiffRiemannianBundle (𝓡 (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
        (fun x : M ↦ TangentSpace (𝓡 (n + 1)) x)]
      [IsRiemannianManifold (𝓡 (n + 1)) M] [CompleteSpace M] [SimplyConnectedSpace M]
      [MeasurableSpace M] [BorelSpace M],
      SectionalCurvatureLE (𝓡 (n + 1)) M 0 →
      ∀ ρ : M → ℝ, ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ ρ →
        (∀ x, ρ x = 0 → mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ρ x ≠ 0) →
        Metric.ediam {x | ρ x < 0} < ⊤ →
        ((n : ℝ≥0∞) + 1) ^ (n + 1) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) *
            riemannianVolume (𝓡 (n + 1)) M {x | ρ x < 0} ^ n ≤
          normalizedHausdorffMeasure n M (frontier {x | ρ x < 0}) ^ (n + 1)

/--
`conjecture` in full, as a statement: for every `n ≥ 1` and every Cartan–Hadamard manifold `M` of
dimension `n + 1` (boundaryless, modelled on `𝓡 (n + 1)`, with a `C^∞` Riemannian metric whose
distance is the Riemannian distance, complete, simply connected, with sectional curvature `≤ 0`),
every bounded set `Ω = {ρ < 0}` given by a `C^∞` function `ρ : M → ℝ` whose differential does not
vanish on `{ρ = 0}` satisfies `(n + 1)^(n+1) ω_{n+1} |Ω|ⁿ ≤ |∂Ω|^(n+1)`, where `|Ω|` is the
Riemannian volume, `|∂Ω|` the normalized `n`-dimensional Hausdorff measure of the frontier of `Ω`
and `ω_{n+1}` the volume of the unit ball of `ℝⁿ⁺¹`.

Ghomi and Spruck (2023, §1; arXiv:2206.06554v2, p. 2) write: "The isoperimetric inequality has been
established in Cartan-Hadamard manifolds only up to dimension 4 [8, 27, 46], … The Cartan-Hadamard
conjecture states that the isoperimetric inequality should hold in all dimensions [15, 28]." There
[8], [27] and [46] are Croke (1984; dimension 4), Kleiner (1992; dimension 3) and Weil (1926;
dimension 2), and [15] is Ghomi and Spruck (2022). Schulze (2020, §1), after listing the cases
proved for sectional curvature bounded above by 0 or by a negative constant (Weil in dimension 2 for
the bound 0, Bol in dimension 2 for a negative bound, Kleiner in dimension 3, Croke in dimension 4
for the bound 0, with a partial extension in dimension 4 for a negative bound by Kloeckner and
Kuperberg), writes: "The remaining cases are open." OpenAI's preprint "Sharp integral fillings in
CAT(0) spaces" (OpenAI Math Release, 23 September 2026; unrefereed) states in its abstract: "In
particular, we prove the Euclidean Cartan-Hadamard isoperimetric conjecture in dimensions at least
three." The unrefereed preprints of S. Chen, M. Ghomi and P. Wang, "The Cartan-Hadamard conjecture
in dimension five" (arXiv:2609.11005, September 2026) and "The isoperimetric inequality and CMC
hypersurfaces in Cartan-Hadamard manifolds" (arXiv:2609.20517, September 2026), and of M. Agnoletto,
M. F. Da Silva, S. Nardulli and R. Resende, "The generalized Cartan-Hadamard conjecture"
(arXiv:2610.37817, October 2026), also claim proofs: in dimension 5, in dimensions from 3 to 9, and
in general, respectively.

Source: M. Ghomi and J. Spruck, Minkowski inequality in Cartan-Hadamard manifolds, Int. Math. Res.
Not. IMRN 2023(20) (2023), 17892–17910, §1, https://doi.org/10.1093/imrn/rnad114; M. Ghomi and J.
Spruck, Total curvature and the isoperimetric inequality in Cartan-Hadamard manifolds, J. Geom.
Anal. 32(2) (2022), Paper No. 50, https://doi.org/10.1007/s12220-021-00801-2; F. Schulze, Optimal
isoperimetric inequalities for surfaces in any codimension in Cartan-Hadamard manifolds, Geom.
Funct. Anal. 30(1) (2020), 255–288, §1, https://doi.org/10.1007/s00039-020-00522-8; A. Weil, Sur les
surfaces à courbure négative, C. R. Acad. Sci. Paris 182 (1926), 1069–1071; B. Kleiner, An
isoperimetric comparison theorem, Invent. Math. 108(1) (1992), 37–47,
https://doi.org/10.1007/BF02100598; C. B. Croke, A sharp four dimensional isoperimetric inequality,
Comment. Math. Helv. 59(1) (1984), 187–192, https://doi.org/10.1007/BF02566344.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Geometry.CartanHadamardConjectureWanted
