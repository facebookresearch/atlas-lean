/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.BalancedTropicalCycles

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.WeightedBalancedPolyhedralComplexWanted

open MathlibExt.AlgebraicGeometry.IntegralTropicalCycles
open MathlibExt.AlgebraicGeometry.BalancedTropicalCycles

/-- **Weighted balanced polyhedral complex.** In the lattice $N = \mathbb{Z}^n$ with
$N_{\mathbb{R}} = \mathbb{R}^n$, a finite rational polyhedral complex $\Sigma$ of pure
dimension $d \ge 1$, with positive integer weights $m(\sigma)$ on every nonempty
$d$-cell. Purity means that every maximal nonempty cell has dimension $d$.
Cells are intersections of finitely many affine half-spaces with integer normals and
real constants; empty cells and cells of other dimensions carry weight zero.
For a nonempty face $\tau$, its parallel saturated lattice is
$N_\tau = N \cap \operatorname{direction}(\operatorname{aff}(\tau))$.
There is a choice of primitive outgoing normal representatives at each nonempty
codimension-one face incidence: $v_{\sigma/\tau} \in N_\sigma$ has nonzero class
in $N/N_\tau$ generating the image of $N_\sigma$, and points into $\sigma$
according to the tangent inequalities at relative-interior points of $\tau$.
For every nonempty ridge $\tau$ of dimension $d-1$,
$\sum_{\sigma \supset \tau,\,\dim\sigma=d} m(\sigma)[v_{\sigma/\tau}] = 0$
in the common quotient $N/N_\tau$, equivalently the sum of weighted representatives
belongs to $N_\tau$.

Maclagan–Sturmfels, *Introduction to Tropical Geometry* (2015), §3.3,
Definition 3.3.1, pp. 110–113, doi:10.1090/gsm/161; Gubler, *A Guide to
Tropicalizations* (2013), §13, Definition 13.1, pp. 176–177,
doi:10.1090/conm/589/11745. -/
def_wanted weightedBalancedPolyhedralComplex (n d : ℕ) :
    {A : WeightedComplex n //
      A.dimension = d ∧ 1 ≤ d ∧
      (∀ i, (A.complex.cell i).carrier.Nonempty →
        (∀ j, (A.complex.cell i).carrier ⊆ (A.complex.cell j).carrier →
          (A.complex.cell j).carrier ⊆ (A.complex.cell i).carrier) →
        (A.complex.cell i).dimension = d) ∧
      (∀ i, (A.complex.cell i).carrier.Nonempty →
        (A.complex.cell i).dimension = d → 0 < A.weight i) ∧
      ∃ N : NormalData A.complex, Balanced A N}

end WantedExt.AlgebraicGeometry.WeightedBalancedPolyhedralComplexWanted
