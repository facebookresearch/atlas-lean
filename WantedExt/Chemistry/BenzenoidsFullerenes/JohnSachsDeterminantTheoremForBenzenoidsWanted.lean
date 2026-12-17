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

Benzenoid systems are drawn in the hexagonal lattice with one third of its edges vertical; peaks
and valleys are taken with respect to the neighbours inside the system, monotone walks strictly
decrease in height, and the peaks and valleys are listed from left to right by their first
lattice coordinate, a positive multiple of their abscissa.

## References

P. John and H. Sachs, *Calculating the numbers of perfect matchings and of spanning trees, Pauling's
orders, the characteristic polynomial, and the eigenvectors of a benzenoid system*, Topics in
Current Chemistry 153 (1990), 145–179, https://doi.org/10.1007/3-540-51505-4_22 (not read;
unverified); S. J. Cyvin and I. Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Lecture Notes
in Chemistry 46, Springer, 1988, https://doi.org/10.1007/978-3-662-00892-8 (not read; unverified);
B.-H. He, J. Langner, R. Podeszwa and H. A. Witek, *Can the John–Sachs Theorem Be Extended to Clar
Covers?*, MATCH Communications in Mathematical and in Computer Chemistry 86 (2021), 141–163,
https://match.pmf.kg.ac.rs/electronic_versions/Match86/n1/match86n1_141-163.pdf; C.-P. Chou and
H. A. Witek, *An Algorithm and FORTRAN Program for Automatic Computation of the Zhang–Zhang
Polynomial of Benzenoids*, MATCH Communications in Mathematical and in Computer Chemistry 68 (2012),
3–30, https://match.pmf.kg.ac.rs/electronic_versions/Match68/n1/match68n1_3-30.pdf.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace WantedExt.Chemistry.BenzenoidsFullerenes

open Domains.Chemistry.BenzenoidsFullerenes

/-- John–Sachs, unbalanced case: a benzenoid system $B$ whose numbers of peaks and of valleys
differ has $K(B) = 0$.

Source: S. J. Cyvin and I. Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Lecture Notes in
Chemistry 46, Springer, 1988, Ch. 14, pp. 245–272 (not read; unverified),
https://doi.org/10.1007/978-3-662-00892-8; B.-H. He, J. Langner, R. Podeszwa and H. A. Witek, *Can
the John–Sachs Theorem Be Extended to Clar Covers?*, MATCH Communications in Mathematical and in
Computer Chemistry 86 (2021), 141–163,
https://match.pmf.kg.ac.rs/electronic_versions/Match86/n1/match86n1_141-163.pdf, §2, p. 143, which
states that a Kekuléan benzenoid has as many peaks as valleys. -/
public theorem_wanted johnSachs_kekuleCount_eq_zero_of_card_peak_ne (B : BenzenoidSystem)
    (h : Nat.card B.Peak ≠ Nat.card B.Valley) : kekuleCount B.graph = 0

/-- John–Sachs determinant theorem, in the monotone-walk form stated by John and Sachs (Theorem 1)
and Cyvin and Gutman (Ch. 3, p. 26), the statement to prove here: if the $k$ peaks
$P_0, \dots, P_{k-1}$ and the $k$ valleys $Q_0, \dots, Q_{k-1}$ of a benzenoid system $B$ are each
listed by strictly increasing first lattice coordinate, then $K(B) = \det W$, where $W_{ij}$ is
the number of monotone walks from $P_i$ to $Q_j$.

Source: P. John and H. Sachs, *Calculating the numbers of perfect matchings and of spanning trees,
Pauling's orders, the characteristic polynomial, and the eigenvectors of a benzenoid system*, Topics
in Current Chemistry 153 (1990), 145–179, https://doi.org/10.1007/3-540-51505-4_22, Theorem 1 (not
read; unverified), as cited in B.-H. He, J. Langner, R. Podeszwa and H. A. Witek, *Can the
John–Sachs Theorem Be Extended to Clar Covers?*, MATCH Communications in Mathematical and in
Computer Chemistry 86 (2021), 141–163,
https://match.pmf.kg.ac.rs/electronic_versions/Match86/n1/match86n1_141-163.pdf, §2, p. 144,
Eq. (2), with the entry for $P_i$ and $Q_j$ the number of Kekulé structures of the region between
them; S. J. Cyvin and I. Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Lecture Notes in
Chemistry 46, Springer, 1988, Ch. 3, p. 26 (not read; unverified), page from the book's subject
index, entries for the John–Sachs theorem and for monotonic paths,
https://doi.org/10.1007/978-3-662-00892-8. -/
public theorem_wanted johnSachs_kekuleCount_eq_det (B : BenzenoidSystem) (k : ℕ)
    (P : Fin k ≃ B.Peak) (Q : Fin k ≃ B.Valley)
    (hP : StrictMono fun i => (P i).1.1.1) (hQ : StrictMono fun j => (Q j).1.1.1) :
    (kekuleCount B.graph : ℤ) = (peakValleyMatrix B (fun i => (P i).1) (fun j => (Q j).1)).det

/-- John–Sachs determinant theorem for arbitrary listings, in the monotone-walk form stated by John
and Sachs (Theorem 1) and Cyvin and Gutman (Ch. 3, p. 26), the statement to prove here: for any
listings $P_0, \dots, P_{k-1}$ of the $k$ peaks and $Q_0, \dots, Q_{k-1}$ of the $k$ valleys of a
benzenoid system $B$, $K(B) = \lvert\det W\rvert$, where $W_{ij}$ is the number of monotone walks
from $P_i$ to $Q_j$.

Source: P. John and H. Sachs, *Calculating the numbers of perfect matchings and of spanning trees,
Pauling's orders, the characteristic polynomial, and the eigenvectors of a benzenoid system*, Topics
in Current Chemistry 153 (1990), 145–179, https://doi.org/10.1007/3-540-51505-4_22, Theorem 1 (not
read; unverified), as cited in B.-H. He, J. Langner, R. Podeszwa and H. A. Witek, *Can the
John–Sachs Theorem Be Extended to Clar Covers?*, MATCH Communications in Mathematical and in
Computer Chemistry 86 (2021), 141–163,
https://match.pmf.kg.ac.rs/electronic_versions/Match86/n1/match86n1_141-163.pdf, §2, p. 144,
Eq. (2), with the entry for $P_i$ and $Q_j$ the number of Kekulé structures of the region between
them; S. J. Cyvin and I. Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Lecture Notes in
Chemistry 46, Springer, 1988, Ch. 3, p. 26 (not read; unverified), page from the book's subject
index, entries for the John–Sachs theorem and for monotonic paths,
https://doi.org/10.1007/978-3-662-00892-8. -/
public theorem_wanted johnSachs_kekuleCount_eq_abs_det (B : BenzenoidSystem) (k : ℕ)
    (P : Fin k ≃ B.Peak) (Q : Fin k ≃ B.Valley) :
    (kekuleCount B.graph : ℤ) = |(peakValleyMatrix B (fun i => (P i).1) (fun j => (Q j).1)).det|

/-- Peak–valley path-system bijection, as Cyvin and Gutman state it (Ch. 3, p. 26, and Ch. 14,
pp. 245–272), the statement to prove here: for listings of the $k$ peaks and the $k$ valleys of a
benzenoid system, the perfect matchings of its graph are in bijection with the families of $k$
pairwise vertex-disjoint monotone walks joining the peaks to the valleys, each family recorded with
the permutation that sends each peak to the valley its walk ends at.

Source: S. J. Cyvin and I. Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Lecture Notes in
Chemistry 46, Springer, 1988, Ch. 3, p. 26 (not read; unverified), page from the book's subject
index, entry for independent monotonic paths, and Ch. 14, pp. 245–272 (not read; unverified),
https://doi.org/10.1007/978-3-662-00892-8. -/
public theorem_wanted johnSachs_perfectMatching_equiv_pathSystem (B : BenzenoidSystem) (k : ℕ)
    (P : Fin k ≃ B.Peak) (Q : Fin k ≃ B.Valley) :
    Nonempty ({M : B.graph.Subgraph // M.IsPerfectMatching} ≃
      B.MonotonePathSystem (fun i => (P i).1) (fun j => (Q j).1))

/-- Every benzenoid system has at least one peak and at least one valley.

Source: B.-H. He, J. Langner, R. Podeszwa and H. A. Witek, *Can the John–Sachs Theorem Be Extended
to Clar Covers?*, MATCH Communications in Mathematical and in Computer Chemistry 86 (2021),
141–163, https://match.pmf.kg.ac.rs/electronic_versions/Match86/n1/match86n1_141-163.pdf, §2,
p. 143, for the definitions of peaks and valleys. The cited source does not state the positivity of
peak and valley counts explicitly; it is part of the statement to prove. -/
public theorem_wanted johnSachs_peak_valley_pos (B : BenzenoidSystem) :
    0 < Nat.card B.Peak ∧ 0 < Nat.card B.Valley

/-- Benzene: a benzenoid system $B$ with one hexagon has one peak and one valley, exactly two
monotone walks from its peak to its valley, and $K(B) = 2$.

Source: C.-P. Chou and H. A. Witek, *An Algorithm and FORTRAN Program for Automatic Computation of
the Zhang–Zhang Polynomial of Benzenoids*, MATCH Communications in Mathematical and in Computer
Chemistry 68 (2012), 3–30,
https://match.pmf.kg.ac.rs/electronic_versions/Match68/n1/match68n1_3-30.pdf, §5, p. 16, Eq. (8),
for $\mathrm{ZZ}(L(1), x) = 2 + x$ (whose value at $x = 0$ is $2$). The cited sources do not state
the single-peak, single-valley and peak–valley matrix values for benzene explicitly; they are part
of the statement to prove. -/
public theorem_wanted johnSachs_benzene (B : BenzenoidSystem) (h : B.hexagons.card = 1) :
    Nat.card B.Peak = 1 ∧ Nat.card B.Valley = 1 ∧
      (∀ (P : B.Peak) (Q : B.Valley), B.monotonePathCount P.1 Q.1 = 2) ∧
      kekuleCount B.graph = 2

end WantedExt.Chemistry.BenzenoidsFullerenes
