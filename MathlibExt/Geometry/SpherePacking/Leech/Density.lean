/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePacking.Leech.Packing
public import MathlibExt.Geometry.SpherePacking.Periodic

/-!
# Density of the Leech lattice packing

The nonzero vectors of the Leech lattice `Λ₂₄` have length at least `2` (minimal norm `4` in the
sense of Conway and Sloane, where the norm of `v` is `v · v`), and its covolume is `1`, so its
packing by open unit balls has density `vol(B₁) / covol(Λ₂₄) = π¹²/12!`. This is the lower bound
in the solution of the sphere packing problem in dimension 24.

## Main results

* `leechLatticePacking`: the Leech lattice as a periodic packing of separation `2`.
* `upperDensity_leechLatticePacking`: its density is `π¹²/12!`.
* `ofReal_le_euclideanPackingDensity_twentyFour`: hence `π¹²/12! ≤ euclideanPackingDensity 24`.

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Springer,
  1999, Ch. 1, §2.5 and Ch. 4, §11.
* H. Cohn, A. Kumar, S. D. Miller, D. Radchenko and M. Viazovska, *The sphere packing problem in
  dimension 24*, Ann. of Math. (2) 185 (2017), 1017–1033.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric

namespace MathlibExt.Geometry.SpherePacking.Leech

/-- **The Leech lattice packing.** The periodic packing in $\mathbb{R}^{24}$ whose set of centers
and lattice of periods are the Leech lattice $\Lambda_{24}$ (`leechLattice`) and whose separation is
$2$, a lower bound on the norms of the nonzero vectors of $\Lambda_{24}$ (`two_le_norm`). -/
def leechLatticePacking : PeriodicPacking 24 :=
  latticePacking leechLattice two_pos fun _ hv hv0 ↦ two_le_norm hv hv0

/-- **Density of the Leech lattice packing.** The periodic packing of $\mathbb{R}^{24}$ by the open
unit balls centered at the points of the Leech lattice $\Lambda_{24}$ (`leechLatticePacking`) has
upper density $\pi^{12} / 12!$.

Source: J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Springer,
1999, Ch. 1, §2.5. -/
theorem upperDensity_leechLatticePacking :
    leechLatticePacking.upperDensity =
      ENNReal.ofReal (Real.pi ^ 12 / (Nat.factorial 12 : ℝ)) := by
  rw [leechLatticePacking, upperDensity_latticePacking _ _ _ (by norm_num),
    covolume_leechLattice, ENNReal.ofReal_one, div_one, show (2 : ℝ) / 2 = 1 by norm_num,
    volume_ball_one]

/-- **Lower bound in dimension 24.** The sphere-packing constant of $\mathbb{R}^{24}$
(`euclideanPackingDensity 24`) is at least $\pi^{12} / 12!$. -/
theorem ofReal_le_euclideanPackingDensity_twentyFour :
    ENNReal.ofReal (Real.pi ^ 12 / (Nat.factorial 12 : ℝ)) ≤ euclideanPackingDensity 24 :=
  upperDensity_leechLatticePacking ▸
    leechLatticePacking.toEuclideanPacking.upperDensity_le_euclideanPackingDensity

end MathlibExt.Geometry.SpherePacking.Leech
