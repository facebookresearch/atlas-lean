/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.BalancedTropicalCycles

/-!
# Weighted balanced polyhedral complexes

The predicate that a weighted integral polyhedral complex is pure, carries positive weights on its
nonempty top-dimensional cells, and is balanced.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.WeightedBalancedPolyhedralComplex

open MathlibExt.AlgebraicGeometry.IntegralTropicalCycles
open MathlibExt.AlgebraicGeometry.BalancedTropicalCycles

/-- **Weighted balanced polyhedral complex.** In the lattice $N = \mathbb{Z}^n$ with
$N_{\mathbb{R}} = \mathbb{R}^n$, a weighted complex `A` of dimension $d$ is a weighted balanced
polyhedral complex if it is pure of dimension $d$ (every maximal nonempty cell has dimension $d$),
its weight $m(\sigma)$ is a positive integer on every nonempty $d$-cell, and, for some choice of
primitive outgoing normal representatives $v_{\sigma/\tau} \in N_\sigma$ at the nonempty
codimension-one face incidences (nonzero class in $N/N_\tau$ generating the image of $N_\sigma$,
pointing into $\sigma$ according to the tangent inequalities at relative-interior points of
$\tau$), every nonempty $(d-1)$-cell $\tau$ satisfies
$\sum_{\sigma \supset \tau,\,\dim\sigma=d} m(\sigma)[v_{\sigma/\tau}] = 0$ in $N/N_\tau$, where
$N_\tau = N \cap \operatorname{direction}(\operatorname{aff}(\tau))$. Cells are intersections of
finitely many affine half-spaces with integer normals and real constants; empty cells and cells of
other dimensions carry weight zero.

Maclagan–Sturmfels, *Introduction to Tropical Geometry* (2015), §3.3, Definition 3.3.1,
doi:10.1090/gsm/161; Gubler, *A Guide to Tropicalizations* (2013), §13, 13.9 (with integer
weights), doi:10.1090/conm/589/11745. -/
def IsWeightedBalancedPolyhedralComplex {n : ℕ} (A : WeightedComplex n) : Prop :=
  (∀ i, (A.complex.cell i).carrier.Nonempty →
      (∀ j, (A.complex.cell i).carrier ⊆ (A.complex.cell j).carrier →
        (A.complex.cell j).carrier ⊆ (A.complex.cell i).carrier) →
      (A.complex.cell i).dimension = A.dimension) ∧
    (∀ i, (A.complex.cell i).carrier.Nonempty →
      (A.complex.cell i).dimension = A.dimension → 0 < A.weight i) ∧
    ∃ N : NormalData A.complex, Balanced A N

end MathlibExt.AlgebraicGeometry.WeightedBalancedPolyhedralComplex
