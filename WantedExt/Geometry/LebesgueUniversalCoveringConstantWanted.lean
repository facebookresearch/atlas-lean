/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.Isometry
public import MathlibExt.Geometry.LebesgueUniversalCoveringJung
public import MathlibExt.Geometry.LebesgueUniversalCoveringHansen
public import MathlibExt.Geometry.LebesgueUniversalCoveringSprague
public import MathlibExt.Geometry.LebesgueUniversalCoveringWidth
public import MathlibExt.Geometry.LebesgueUniversalCoveringConstantPal1920HexagonUpperBoundHolds
public import MathlibExt.Geometry.LebesgueUniversalCoveringConstantPal1920TruncatedHexagonUpperBoundHolds

/-!
# Lebesgue universal covering constant

The constant is the infimal area of a nonempty convex planar set containing a
congruent copy of every nonempty convex planar set of diameter exactly one.
Area is planar Lebesgue measure; congruences include reflections.

The bounds and reductions below are known results requested as `theorem_wanted`,
not assumptions or proofs. Source: optimization catalogue, constant 13b.

The definitions of universal convex covers, of planar area and of the constant
(`lebesgueUniversalCoveringConstant`), and the proved disk lower bound, are in
`MathlibExt/Geometry/LebesgueUniversalCoveringConstant.lean`. This module imports them through
`MathlibExt/Geometry/LebesgueUniversalCoveringJung.lean`, which proves Jung's upper bound.
The statement of Pál's hexagon bound (`pal1920HexagonUpperBound`) is defined, and its proof
(`pal1920HexagonUpperBound_holds`) is given, in
`MathlibExt/Geometry/LebesgueUniversalCoveringConstantPal1920HexagonUpperBoundHolds.lean`,
which this module imports.
The statement of Pál's truncated hexagon bound (`pal1920TruncatedHexagonUpperBound`) is defined,
and its proof (`pal1920TruncatedHexagonUpperBound_holds`) is given, in
`MathlibExt/Geometry/LebesgueUniversalCoveringConstantPal1920TruncatedHexagonUpperBoundHolds.lean`,
which this module imports.
-/

namespace MathlibExt.Geometry.LebesgueUniversalCoveringConstantWanted

@[expose] public noncomputable section

/-- **Statement of the existence of a minimal universal convex cover.** This proposition states
that some nonempty convex set $\Omega$ in the Euclidean plane $\mathbb{R}^2$ is a universal convex
cover, that is, for every nonempty convex set $K \subseteq \mathbb{R}^2$ of diameter $1$ some
isometry $e$ of the plane onto itself satisfies $e(K) \subseteq \Omega$, and that the area (planar
Lebesgue measure) of $\Omega$ equals the Lebesgue universal covering constant, the infimum of the
areas of all universal convex covers.

The existence of such a cover follows from the Blaschke selection theorem. -/
def elekes1994MinimalCoverExists : Prop :=
  ∃ Ω : Set Plane,
    IsUniversalConvexCover Ω ∧
      planarArea Ω = lebesgueUniversalCoveringConstant

/-- **Statement of the Baez–Bagdasaryan–Gibbs upper bound.** This is the proposition that there
is a real number $b$ with $0.844115297128419059 \le b < 0.844115297128419060$ such that the
Lebesgue universal covering constant (the infimum of the areas of universal convex covers) is at
most $b$.

The 18 printed digits are a truncation of the bound, not its exact value. -/
def bbg2015ApproximateUpperBound : Prop :=
  ∃ b : ℝ,
    0.844115297128419059 ≤ b ∧
      b < 0.844115297128419060 ∧
        lebesgueUniversalCoveringConstant ≤ ENNReal.ofReal b

/-- **Statement of Gibbs's upper bound.** This proposition states that the Lebesgue universal
covering constant, the infimum of the areas of the nonempty convex sets in the Euclidean plane that
contain a congruent copy of every nonempty convex planar set of diameter $1$, is at most
$0.8440935944$. -/
def gibbs2018UpperBound : Prop :=
  lebesgueUniversalCoveringConstant ≤ ENNReal.ofReal 0.8440935944

/-- **Statement of Elekes's disk-and-triangle lower bound.** This is the proposition that the
Lebesgue universal covering constant (the infimum of the areas of universal convex covers) is at
least $0.8257$.

The bound comes from simultaneously covering a disk and an equilateral triangle of diameter $1$. -/
def elekes1994DiskTriangleLowerBound : Prop :=
  ENNReal.ofReal 0.8257 ≤ lebesgueUniversalCoveringConstant

/-- **Statement of Elekes's regular-polygon lower bound.** This proposition states that the Lebesgue
universal covering constant, the infimum of the areas of the nonempty convex sets in the Euclidean
plane that contain a congruent copy of every nonempty convex planar set of diameter $1$, is at
least $0.8271$.

This is Elekes's finite-decimal lower bound, obtained using regular $3^j$-gons as well. -/
def elekes1994RegularPolygonLowerBound : Prop :=
  ENNReal.ofReal 0.8271 ≤ lebesgueUniversalCoveringConstant

/-- **Statement of the Brass–Sharifi lower bound.** This is the proposition that the Lebesgue
universal covering constant (the infimum of the areas of universal convex covers) is at least
$0.832$.

Brass and Sharifi obtained this bound by a rigorous computer-aided argument. -/
def brassSharifi2005LowerBound : Prop :=
  ENNReal.ofReal 0.832 ≤ lebesgueUniversalCoveringConstant

/-- **Existence of a minimal universal cover.** There is a universal convex cover $\Omega$ (a
nonempty convex planar set containing a congruent copy of every nonempty convex planar set of
diameter $1$) whose Lebesgue area equals the Lebesgue universal covering constant, the infimum of
the areas of all universal convex covers.

Source: Elekes, Generalized breadths, circular Cantor sets, and the least area UCC (1994). -/
theorem_wanted elekes1994MinimalCoverExists_holds : elekes1994MinimalCoverExists

/-- **Baez–Bagdasaryan–Gibbs upper bound.** There is a real number $b$ with
$0.844115297128419059 \le b < 0.844115297128419060$ such that the Lebesgue universal covering
constant (the infimum of the areas of universal convex covers) is at most $b$.

Source: Baez, Bagdasaryan and Gibbs, The Lebesgue universal covering problem (2015). -/
theorem_wanted bbg2015ApproximateUpperBound_holds : bbg2015ApproximateUpperBound

/-- **Gibbs's upper bound for Lebesgue's covering problem.** The Lebesgue universal covering
constant, the infimum of the areas of the nonempty convex sets in the Euclidean plane that contain a
congruent copy of every nonempty convex planar set of diameter $1$, is at most $0.8440935944$.

Source: Gibbs, An Upper Bound for Lebesgue's Covering Problem (2018). -/
theorem_wanted gibbs2018UpperBound_holds : gibbs2018UpperBound

/-- **Elekes's disk-and-triangle lower bound.** The Lebesgue universal covering constant (the
infimum of the areas of universal convex covers) is at least $0.8257$.

Source: Elekes (1994), disk and equilateral triangle lower bound. -/
theorem_wanted elekes1994DiskTriangleLowerBound_holds : elekes1994DiskTriangleLowerBound

/-- **Elekes's regular-polygon lower bound for Lebesgue's covering problem.** The Lebesgue universal
covering constant, the infimum of the areas of the nonempty convex sets in the Euclidean plane that
contain a congruent copy of every nonempty convex planar set of diameter $1$, is at least $0.8271$.

Source: Elekes (1994), additional regular polygon lower bound. -/
theorem_wanted elekes1994RegularPolygonLowerBound_holds : elekes1994RegularPolygonLowerBound

/-- **Brass–Sharifi lower bound.** The Lebesgue universal covering constant (the infimum of the
areas of universal convex covers) is at least $0.832$.

Source: Brass and Sharifi, A lower bound for Lebesgue's universal cover problem (2005). -/
theorem_wanted brassSharifi2005LowerBound_holds : brassSharifi2005LowerBound

end

end MathlibExt.Geometry.LebesgueUniversalCoveringConstantWanted
