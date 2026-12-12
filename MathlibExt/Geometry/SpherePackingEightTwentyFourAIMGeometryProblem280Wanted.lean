/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Optimal sphere packing densities in dimensions 8 and 24 (AIM sphere packings, Question 1)

AIM workshop Sphere packings, lattices, groups and infinite dimensional algebra, problems, Question
1 (S. Miller and H. Cohn): can the technique of Cohn-Elkies prove that the `E₈` and Leech lattices
have the highest sphere packing densities in dimensions 8 and 24, respectively? The list adds that a
positive answer is the complete solution of the sphere packing problem there.
-/

module

public import MathlibExt.Geometry.Spherical.KeplerPackingComparison
import MathlibExt.Geometry.SpherePacking.Dim8.MainTheorem
import MathlibExt.Geometry.SpherePacking.Dim24.MainTheorem

@[expose] public section

namespace MathlibExt.Geometry.SpherePackingEightTwentyFourAIMGeometryProblem280Wanted

/-!
Source: AIM workshop Sphere packings, lattices, groups and infinite dimensional algebra, problems
compiled by L. Carbone, Question 1 (contributed by S. Miller and H. Cohn),
https://aimath.org/WWN/spherepacking/spherepacking.pdf. UnsolvedMath record UM-20001942
(`AIM-GEOMETRY-0280`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Densities are those of `MathlibExt.Geometry.KeplerPackingComparison`: a packing is a set of centres
whose open unit balls are pairwise disjoint, its density is the limit superior of the covered
fraction of `B_R(0)`, and `Δ d` is the supremum over all packings, lattice or not. The answer is
stated as the optimal densities: `π⁴/384` is the density of the `E₈` lattice packing and `π¹²/12!`
that of the Leech lattice packing (both papers).

The proof follows both papers: the Cohn-Elkies linear programming bound
(`MathlibExt.Geometry.SpherePacking.euclideanPackingDensity_le_cohnElkies`) applied to Viazovska's
magic function in `ℝ⁸` and to the Cohn-Kumar-Miller-Radchenko-Viazovska magic function in `ℝ²⁴`,
with the modular form inequalities proved by S. Lee's method (arXiv:2406.14659), together with the
densities of the `E₈` and Leech lattice packings. The statement does not record the method clause
of the question.
-/

open MathlibExt.Geometry.KeplerPackingComparison (Δ)

/-- AIM Sphere packings, lattices, and infinite dimensional algebra, Question 1, as a claim on the
optimal densities: the largest density of a packing of unit balls is $\pi^4/384$ (the density of
the $E_8$ lattice packing) in $\mathbb{R}^8$ and $\pi^{12}/12!$ (the density of the Leech lattice
packing) in $\mathbb{R}^{24}$. -/
def spherePackingDensityEightTwentyFour : Prop :=
  Δ 8 = Real.pi ^ 4 / 384 ∧ Δ 24 = Real.pi ^ 12 / (Nat.factorial 12 : ℝ)

/--
Resolved true: Viazovska proved that no packing of unit balls in $\mathbb{R}^8$ is denser than the
$E_8$ lattice packing (density $\pi^4/384$), and Cohn, Kumar, Miller, Radchenko and Viazovska that
the Leech lattice packing (density $\pi^{12}/12!$) is optimal in $\mathbb{R}^{24}$, both with the
Cohn-Elkies linear programming bound. Source: AIM workshop Sphere packings, lattices, groups and
infinite dimensional algebra, problems compiled by L. Carbone, Question 1 (contributed by S. Miller
and H. Cohn), https://aimath.org/WWN/spherepacking/spherepacking.pdf; resolution: M. S. Viazovska,
The sphere packing problem in dimension 8, Ann. of Math. (2) 185 (2017), no. 3, 991-1015,
arXiv:1603.04246; H. Cohn, A. Kumar, S. D. Miller, D. Radchenko and M. Viazovska, The sphere
packing problem in dimension 24, Ann. of Math. (2) 185 (2017), no. 3, 1017-1033, arXiv:1603.06518,
Viazovska, Theorem 1: no packing of unit balls in $\mathbb{R}^8$ has density greater than that of
the $E_8$ lattice packing, $\Delta_8 = \pi^4/384 \approx 0.25367$ (introduction), via an optimal
Cohn-Elkies function (https://doi.org/10.4007/annals.2017.185.3.7);
Cohn-Kumar-Miller-Radchenko-Viazovska, Theorem 1.1: the Leech lattice achieves the optimal sphere
packing density in $\mathbb{R}^{24}$, namely $\pi^{12}/12! = 0.0019295743\ldots$, via the linear
programming bound, https://doi.org/10.4007/annals.2017.185.3.8.
-/
theorem spherePackingDensityEightTwentyFour_holds : spherePackingDensityEightTwentyFour :=
  ⟨MathlibExt.Geometry.SpherePacking.optimalDensity_eight,
    MathlibExt.Geometry.SpherePacking.Dim24.optimalDensity_twentyFour⟩

end MathlibExt.Geometry.SpherePackingEightTwentyFourAIMGeometryProblem280Wanted
