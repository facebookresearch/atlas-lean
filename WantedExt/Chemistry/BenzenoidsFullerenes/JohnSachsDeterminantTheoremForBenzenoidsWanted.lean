/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Domains.Chemistry.BenzenoidsFullerenes.BenzenoidFullereneModels

/-!
# John–Sachs determinant theorem for Kekulé counts of benzenoids

The number of Kekulé structures of a benzenoid system drawn with vertical edges is the
determinant of the matrix counting monotone downward paths from its peaks to its valleys, and it
is zero when peaks and valleys are unequal in number.

Conventions are those of `BenzenoidFullereneModels`: the hexagonal lattice in brick-wall
coordinates on `ℤ × ℤ` with heights `hexHeight`, the abscissa of `(i, j)` a positive multiple
of `i`, benzenoid systems recorded by their hexagons, peaks and valleys taken with respect to
the neighbours inside the system, and monotone paths strictly decreasing in height.

Sources: P. John and H. Sachs, *Calculating the numbers of perfect matchings and of spanning
trees, Pauling's orders, the characteristic polynomial, and the eigenvectors of a benzenoid
system*, Topics in Current Chemistry 153 (1990), 145–179,
https://doi.org/10.1007/3-540-51505-4_22; S. J. Cyvin and I. Gutman, *Kekulé Structures in
Benzenoid Hydrocarbons*, Springer, 1988, https://doi.org/10.1007/978-3-662-00892-8.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace WantedExt.Chemistry.BenzenoidsFullerenes

open Domains.Chemistry.BenzenoidsFullerenes

/-- The peak–valley path matrix `W` of a benzenoid system for listings `P` of sources and `Q`
of targets: `W i j` is the number of monotone paths from `P i` to `Q j`.

Source: P. John and H. Sachs, Topics in Current Chemistry 153 (1990), 145–179,
https://doi.org/10.1007/3-540-51505-4_22. -/
noncomputable def peakValleyMatrix (B : BenzenoidSystem) {k : ℕ} (P Q : Fin k → B.Vertex) :
    Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i j => (B.monotonePathCount (P i) (Q j) : ℤ)

/-- John–Sachs, unbalanced case: if a benzenoid system has a different number of peaks and of
valleys, it has no Kekulé structure.

Source: P. John and H. Sachs, Topics in Current Chemistry 153 (1990), 145–179,
https://doi.org/10.1007/3-540-51505-4_22; Cyvin and Gutman, *Kekulé Structures in Benzenoid
Hydrocarbons*, Springer, 1988, https://doi.org/10.1007/978-3-662-00892-8. -/
public theorem_wanted johnSachs_kekuleCount_eq_zero_of_card_peak_ne (B : BenzenoidSystem)
    (h : Nat.card B.Peak ≠ Nat.card B.Valley) : kekuleCount B.graph = 0

/-- John–Sachs determinant theorem: if the `k` peaks `P 0, …, P (k - 1)` and the `k` valleys
`Q 0, …, Q (k - 1)` of a benzenoid system are each listed from left to right (strictly
increasing abscissa), then `K(B) = det W`. When two peaks or two valleys share an abscissa no
such listing exists and the statement is vacuous; the absolute-value form below covers every
listing.

Source: P. John and H. Sachs, Topics in Current Chemistry 153 (1990), 145–179,
https://doi.org/10.1007/3-540-51505-4_22. -/
public theorem_wanted johnSachs_kekuleCount_eq_det (B : BenzenoidSystem) (k : ℕ)
    (P : Fin k ≃ B.Peak) (Q : Fin k ≃ B.Valley)
    (hP : StrictMono fun i => (P i).1.1.1) (hQ : StrictMono fun j => (Q j).1.1.1) :
    (kekuleCount B.graph : ℤ) = (peakValleyMatrix B (fun i => (P i).1) (fun j => (Q j).1)).det

/-- John–Sachs determinant theorem for arbitrary listings: for any orderings of the `k` peaks
and of the `k` valleys, `K(B) = |det W|`.

Source: P. John and H. Sachs, Topics in Current Chemistry 153 (1990), 145–179,
https://doi.org/10.1007/3-540-51505-4_22. -/
public theorem_wanted johnSachs_kekuleCount_eq_abs_det (B : BenzenoidSystem) (k : ℕ)
    (P : Fin k ≃ B.Peak) (Q : Fin k ≃ B.Valley) :
    (kekuleCount B.graph : ℤ) = |(peakValleyMatrix B (fun i => (P i).1) (fun j => (Q j).1)).det|

/-- The Kekulé structures of a benzenoid system with `k` peaks and `k` valleys are in bijection
with the families of `k` pairwise vertex-disjoint monotone paths joining the peaks to the
valleys.

Source: P. John and H. Sachs, Topics in Current Chemistry 153 (1990), 145–179,
https://doi.org/10.1007/3-540-51505-4_22; Cyvin and Gutman, *Kekulé Structures in Benzenoid
Hydrocarbons*, Springer, 1988, https://doi.org/10.1007/978-3-662-00892-8. -/
public theorem_wanted johnSachs_perfectMatching_equiv_pathSystem (B : BenzenoidSystem) (k : ℕ)
    (P : Fin k ≃ B.Peak) (Q : Fin k ≃ B.Valley) :
    Nonempty ({M : B.graph.Subgraph // M.IsPerfectMatching} ≃
      B.MonotonePathSystem (fun i => (P i).1) (fun j => (Q j).1))

/-- Every benzenoid system has at least one peak (a highest vertex) and at least one valley.

Source: Cyvin and Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Springer, 1988,
https://doi.org/10.1007/978-3-662-00892-8. -/
public theorem_wanted johnSachs_peak_valley_pos (B : BenzenoidSystem) :
    0 < Nat.card B.Peak ∧ 0 < Nat.card B.Valley

/-- Benzene: a benzenoid system with one hexagon has one peak and one valley, joined by exactly
two monotone paths, and `K = 2`.

Source: P. John and H. Sachs, Topics in Current Chemistry 153 (1990), 145–179,
https://doi.org/10.1007/3-540-51505-4_22. -/
public theorem_wanted johnSachs_benzene (B : BenzenoidSystem) (h : B.hexagons.card = 1) :
    Nat.card B.Peak = 1 ∧ Nat.card B.Valley = 1 ∧
      (∀ (P : B.Peak) (Q : B.Valley), B.monotonePathCount P.1 Q.1 = 2) ∧
      kekuleCount B.graph = 2

end WantedExt.Chemistry.BenzenoidsFullerenes
